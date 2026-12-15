"""Numerical illustration of demand smoothing in the bargaining section. Standard Python 3.9+.

Log-domain root bracketing avoids overflow even for k=exp(2000).
The proof is in ../proofs/demand_smoothing_proof.md. Float checks are diagnostics.
"""
from math import exp, log, log1p, inf

TARGETS = tuple(i/8 for i in range(1,8) if i != 4)
C = 8.0
NINF = -inf

def logsum(values):
    m = max(values)
    return m if m == NINF else m + log(sum(exp(q-m) for q in values))

def g(t):
    return NINF if t<=0 else t-1/t

def gp(t):
    return NINF if t<=0 else g(t)+log1p(t**-2)

def log_parts(x,y):
    """log(F), log(F_x), log(F_y) for one common symmetric penalty."""
    s=x+y-1
    values,dx,dy=[g(s)],[gp(s)],[gp(s)]
    for a in TARGETS:
        u,v=C*(x-a),C*(y-(1-a))
        if min(u,v)>0:
            values.append(g(u)+g(v))
            dx.append(log(C)+gp(u)+g(v))
            dy.append(log(C)+g(u)+gp(v))
    return tuple(logsum(w) for w in (values,dx,dy))

def equations(x,y,L):
    _,dx,dy=log_parts(x,y)
    return L+log(x)+dx,L+log(y)+dy

def between(fn,lo,hi):
    assert fn(lo)<=0<=fn(hi), (fn(lo),fn(hi))
    for _ in range(62):
        mid=(lo+hi)/2
        if fn(mid)<0:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2

def point(a,r,L):
    b=1-a
    v=between(lambda v: equations(a+r*v,b+v,L)[0],0.0,0.02)
    return a+r*v,b+v

def solve(a,L):
    if a==0.5:
        return point(a,1.0,L)
    if a<0.5:
        return solve(1-a,L)[::-1]
    def error(r):
        x,y=point(a,r,L)
        return equations(x,y,L)[1]
    r=between(error,1.0,3.0)
    return point(a,r,L)

def acceptance(x,y,L):
    lval=L+log_parts(x,y)[0]
    return 0.0 if lval>7 else exp(-exp(lval))

def verify():
    last={a:1.0 for a in TARGETS+(0.5,)}
    for L in (50,200,2000):
        print("log(k) =", L)
        print("target       x           y         h         payoff1     payoff2")
        mid=solve(0.5,L)
        benchmark=mid[0]*mid[1]*acceptance(*mid,L)
        for a in sorted(last):
            x,y=solve(a,L)
            h=acceptance(x,y,L)
            assert x+y>1 and 0<h<1 and abs(acceptance(y,x,L)-h)<1e-10
            assert max(map(abs,equations(x,y,L)))<1e-7
            if a!=0.5:
                assert x*y*h<benchmark
            err=max(abs(x-a),abs(y-(1-a)))
            assert err<last[a]
            last[a]=err
            for who,other in [(x,y),(y,x)]:
                for i in range(1201):
                    d=i/1000
                    assert d*acceptance(d,other,L)<=who*h+1e-9
            print(f"{a:5.3f}   {x:10.7f}  {y:10.7f}  {h:10.7f}  {h*x:10.7f}  {h*y:10.7f}")
    print("21 profiles passed both first-order checks and 50,442 grid deviations.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
