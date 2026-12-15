"""Floating-point illustration for demand_smoothing_proof.md.

Evaluates the fixed smoothing function F of that file, truncated at dyadic
level six, at three values of k (log k = 500, 1500, 5000) and seven target
divisions j/8. It finds points satisfying both first-order conditions and
tests unilateral deviations on a grid. It proves nothing: the proof is in
demand_smoothing_proof.md. Python 3.9+, standard library only, log
arithmetic, floating point. Run with assertions enabled (python3 -I).
"""
from math import exp, log, log1p, inf

def knots(last_level=6):
    n=0
    for level in range(2,last_level+1):
        m=2**level
        for j in range(m//2+1,m,2):
            n+=1
            a=j/m
            logweight=-n*log(2)-m**4/4096
            yield a,logweight
            yield 1-a,logweight

KNOTS=tuple(knots())
NINF=-inf

def lsum(vals):
    m=max(vals)
    return m if m==NINF else m+log(sum(exp(t-m) for t in vals))

def log_parts(x,y):
    s=x+y-1
    if s<=0: return NINF,NINF,NINF
    lg=s-1/s**2
    values,dx,dy=[lg],[lg+log1p(2/s**3)],[lg+log1p(2/s**3)]
    for a,lw in KNOTS:
        u,v=8*(x-a),8*(y-(1-a))
        if min(u,v)>0:
            lz=lw+u-1/u+v-1/v
            values.append(lz)
            dx.append(lz+log(8)+log1p(1/u**2))
            dy.append(lz+log(8)+log1p(1/v**2))
    return tuple(lsum(group) for group in (values,dx,dy))

def log_foc(x,y,L):
    _,dx,dy=log_parts(x,y)
    return L+log(x)+dx,L+log(y)+dy

def root(fn,lo,hi):
    assert fn(lo)<=0<=fn(hi)
    for _ in range(55):
        mid=(lo+hi)/2
        if fn(mid)<0: lo=mid
        else: hi=mid
    return (lo+hi)/2

def pair(a,r,L):
    b=1-a
    v=root(lambda t: log_foc(a+r*t,b+t,L)[0],0,0.05)
    return a+r*v,b+v

def equilibrium(a,L):
    if a==0.5: return pair(a,1,L)
    if a<0.5: return equilibrium(1-a,L)[::-1]
    def right(r):
        return log_foc(*pair(a,r,L),L)[1]
    r=root(right,1.,3.)
    return pair(a,r,L)

def h(x,y,L):
    log_penalty=L+log_parts(x,y)[0]
    return 0. if log_penalty>7 else exp(-exp(log_penalty))

def main():
    last={j/8:1 for j in range(1,8)}
    checked=0
    for L in (500,1500,5000):
        print("log(k) =",L,"; dyadic levels 2 through 6")
        print("split     x          y          h          payoff1    payoff2")
        x0,y0=equilibrium(0.5,L)
        bench=x0*y0*h(x0,y0,L)
        for a in sorted(last):
            x,y=equilibrium(a,L)
            p=h(x,y,L)
            assert 0<p<1 and 1<x+y<1.1
            err=max(map(abs,log_foc(x,y,L)))
            assert err<1e-6,(x,y,err)
            assert abs(h(y,x,L)-p)<1e-9
            assert a==0.5 or x*y*p<bench
            assert max(abs(x-a),abs(y-(1-a)))<last[a]
            last[a]=max(abs(x-a),abs(y-(1-a)))
            for who,other in [(x,y),(y,x)]:
                for j in range(1201):
                    d=j/1000
                    assert d*h(d,other,L)<=who*p+1e-9
                    checked+=1
            print(f"{a:.3f}  {x:.7f}  {y:.7f}  {p:.7f}  {x*p:.7f}  {y*p:.7f}")
    print("21 profiles passed two first-order checks each and",checked,"grid deviations.")
    print("Tail bound on [0,1.2]^2 for k times omitted terms and each first derivative:")
    print("at most exp(30 + 5000 - 128**4/4096) = exp(-60506).")

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    main()
