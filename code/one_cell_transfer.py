"""One-cell transfer family. Exact arithmetic, no floating-point comparisons."""
from fractions import Fraction as F
import csv
import io
from pathlib import Path
from decimal import Decimal, localcontext

def fmt(x,d=15):
    with localcontext() as ctx:
        ctx.prec = 100
        return format(Decimal(x.numerator)/Decimal(x.denominator), f".{d}f")

def avg(x,y):
    return sum(a*b for a,b in zip(x,y))

def mul(A,x):
    return tuple(avg(row,x) for row in A)

def trans(A):
    return tuple(zip(*A))

def solve(A,b):
    # Exact Gauss-Jordan. A missing pivot would invalidate the rank test.
    rows = [list(map(F,r)) + [F(t)] for r,t in zip(A,b)]
    n = len(b)
    for j in range(n):
        k = next(k for k in range(j,n) if rows[k][j])
        rows[k],rows[j] = rows[j],rows[k]
        scale = rows[j][j]
        rows[j] = [s/scale for s in rows[j]]
        for i in range(n):
            if i != j:
                t = rows[i][j]
                rows[i] = [x-t*y for x,y in zip(rows[i],rows[j])]
    return tuple(r[-1] for r in rows)

def indifference(A):
    n = len(A)
    out = solve([tuple(row)+(-1,) for row in A] + [(1,)*n + (0,)], [0]*n+[1])
    return out[:-1], out[-1]

def game(h,a,b):
    d = ((2,1),(1,3))
    base = (10*h,20*h,1-20*h,1-10*h)
    I = range(4)
    M = tuple(tuple((-1)**(i+j)*h*d[i//2][j//2] +
                    4*a*(i==j==0) + b*(i>=2 and j>=2) for j in I) for i in I)
    A = tuple(tuple(base[j]+M[i][j] for j in I) for i in I)
    B = tuple(tuple(base[i]-M[i][j] for j in I) for i in I)
    r = 1/(1+b/a+3*b/(5*h))
    t = b*r/(5*h)
    x = ((1-r-3*t)/2, (1-r+3*t)/2, (r+t)/2, (r-t)/2)
    assert sum(x)==1 and min(x)>0 and M == trans(M)
    assert indifference(M)==(x,b*r)
    assert indifference(trans(M))==(x,b*r)
    u,v = 15*h + (1-30*h+3*b)*r, 15*h + (1-30*h+b)*r
    assert indifference(A)==(x,u) and indifference(trans(B))==(x,v)
    assert mul(A,x)==(u,)*4 and mul(trans(B),x)==(v,)*4
    for T in (A,B):
        vals = sorted(y for row in T for y in row)
        assert 0 < vals[0] and vals[-1] < 1
        assert min(y-z for z,y in zip(vals,vals[1:])) > 9*h/10
    return A,B,x,(u,v)

def tv(x,y):
    return sum(abs(a-b) for a,b in zip(x,y))/2

def order(T):
    return sorted(range(16),key=lambda i:T[i//4][i%4])

def update(M,x):
    v = mul(M,x)
    u = avg(x,v)
    g = [max(0,t-u) for t in v]
    return tuple((a+b)/(1+sum(g)) for a,b in zip(x,g)),max(g)

def inspect(N,h,export=False):
    assert N>=100/h and 0<h<=F(1,1000)
    b=F(1,N*N)
    a0,a1=F(1,N**3),F(1,N)
    low=game(h,a0,b)
    high=game(h,a1,b)
    A0,B0,x0,p0=low
    A1,B1,x1,p1=high
    delta=4*(a1-a0)
    assert delta < F(4,N)
    assert order(A0)==order(A1) and order(B0)==order(B1)
    data=[]
    same=True
    for i in range(4):
        for j in range(4):
            u0,v0,u1,v1 = [M[i][j] for M in (A0,B0,A1,B1)]
            assert u0+v0==u1+v1
            assert u1-u0==v0-v1==delta*(i==j==0)
            same &= fmt(u0,6)==fmt(u1,6) and fmt(v0,6)==fmt(v1,6)
            data.append([i+1,j+1,u0,v0,u1,v1,fmt(u0,6),fmt(v0,6),fmt(u1,6),fmt(v1,6)])
    if export:
        assert same
        with io.StringIO(newline="") as f:
            w=csv.writer(f)
            w.writerow(["row","column","low_row_exact","low_col_exact","high_row_exact","high_col_exact",
                        "low_row_6dp","low_col_6dp","high_row_6dp","high_col_6dp"])
            w.writerows(data)
            target=Path(__file__).with_name("payoffs.csv")
            raw=f.getvalue().encode("utf-8")
            if target.exists():
                assert target.read_bytes()==raw
            else:
                target.write_bytes(raw)
    gaps=[b-a for a,b in zip(p0,p1)]
    print(f"N={N}, h={h}, only cell (1,1) changes, transfer={delta}.")
    print("  Same rank order, exact cell totals. Six-decimal tables identical:",same)
    for which,(_,_,x,p) in (("low",low),("high",high)):
        print(" ",which,"either player's probabilities:",", ".join(fmt(a) for a in x))
        print(" ",which,"payoffs:",", ".join(fmt(a) for a in p))
    d=tv(x0,x1)
    assert d==sum(x1[2:])-sum(x0[2:])
    print("  TV per player:",fmt(d),"payoff increases:",", ".join(fmt(a) for a in gaps))
    for name,(A,B,x,_),y in (("low",low,x1),("high",high,x0)):
        assert all(update(T,x)==(x,0) for T in (A,trans(B)))
        crossed=[update(T,y) for T in (A,trans(B))]
        assert all(0<r<delta and tv(t,y)<=4*delta for t,r in crossed)
        print(f"  Other profile in {name} game, regrets: "+", ".join(format(Decimal(r.numerator)/Decimal(r.denominator),".12E") for t,r in crossed))
    if export:
        assert d>F(99999999999,100000000000) and min(gaps)>F(96999999999,100000000000)
        assert delta < F(4,10**12)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions on.")
    for n in (10**5,10**8,10**12):
        inspect(n,F(1,1000),export=(n==10**12))
    inspect(10**12,F(1,10000))
    print("All equilibrium, uniqueness-system, ranking and transfer checks passed.")

