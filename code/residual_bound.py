"""Exact checks of the residual lower bound for Nash's map and its two examples."""
from fractions import Fraction as F
from itertools import product


def compositions(k, total):
    # Same helper as in limit_map_controls.py, inlined so this file runs alone.
    if k == 1:
        yield (total,)
    else:
        for b in range(total+1):
            for rem in compositions(k-1, total-b):
                yield (b,)+rem

def test_bound(m,r,d):
    """Test d >= the stated minimum without floating point square roots."""
    assert 0 <= r <= 1 and 0 <= d <= 1
    if r == 0:
        assert d == 0
        return
    if m == 2:
        assert d*(1+r) >= r*r
        return
    k=m-2
    h=r*(1-r)
    if r*r > h and k*(r*r-h)**2 > 4*(1+r)**2*h:
        # z = sqrt(h/k). Test d*(1+r+sqrt(k*h)) >= r.
        t=r-d*(1+r)
        assert t <= 0 or t*t <= d*d*k*h
    else:
        # z0 solves k*z0**2 + 2*(1+r)*z0 - r**2 = 0.
        assert k*d*d+4*(1+r)*d >= 4*r*r

def check_groups(entries):
    # Each entry is (multiplicity, probability per move, payoff).
    m=sum(n for n,_,_ in entries)
    assert sum(n*x for n,x,_ in entries)==1
    assert all(n>=1 and 0<=x<=1 and 0<=v<=1 for n,x,v in entries)
    u=sum(n*x*v for n,x,v in entries)
    r=max(v for _,_,v in entries)-u
    G=sum(n*max(F(0),v-u) for n,_,v in entries)
    change=[(x+max(F(0),v-u))/(1+G)-x for n,x,v in entries]
    assert sum(n*t for (n,x,v),t in zip(entries,change))==0
    d=sum(n*abs(t) for (n,x,v),t in zip(entries,change))/2
    test_bound(m,r,d)
    return u,r,d,change

def main():
    for k,v,x,bottom,expected in [
        (9,F(1,3),F(1,15),F(2,5),F(4,15)),
        (40000,F(101,500),F(1,40400),F(1,101),F(4,409))]:
        u,r,d,delta=check_groups([(1,F(0),F(1)),(k,x,v),(1,bottom,F(0))])
        assert (u,r,d)==(F(1,5),F(4,5),expected)
        assert delta==[expected,0,-expected]
        assert (r-d*(1+r))**2==d*d*k*r*(1-r)
        assert r-d*(1+r)>=0
        print(f"{k+2:,} moves: mean {u}, deviation gain {r}, mass moved {d}.")
    count=0
    for m in (2,3,4):
        for x in compositions(m,4):
            for v in product(range(4),repeat=m):
                check_groups([(1,F(a,4),F(b,3)) for a,b in zip(x,v)])
                count+=1
    print(f"{count:,} exact grid tests of the lower bound passed.")

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Do not run with -O.")
    main()
