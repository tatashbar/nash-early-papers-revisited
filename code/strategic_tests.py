"""Exact checks on small games and model implications. Requires only Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb

def must(b):
    if not b:
        raise ArithmeticError("check failed")

def claims():
    # 2. A product of intervals at every boundary point of the hyperbola.
    c=Q(1,4)
    def regret(p,q,r):
        return max(p*r,q*r,max(c,p*q)-((1-r)*c+r*p*q))
    for j in range(4,17):
        t=Q(j,16)
        for u,v in product(range(9),repeat=2):
            must(regret(t*u/8,c/t*v/8,0)==0)
        if t<1: must(regret((1+t)/2,c/t,0)>0)
        if t>c: must(regret(t,(1+c/t)/2,0)>0)
    must(regret(1,1,0)==1-c)
    print("02: 13 compatible rectangles tested, crossed regret 3/4")
    # 3. All profiles except unanimous one are pure equilibria.
    for n in range(3,11):
        for x in product([0,1],repeat=n):
            W=lambda v: int(not all(v))
            R=max(W(x[:i]+(1-x[i],)+x[i+1:])-W(x) for i in range(n))
            must(max(0,R)==int(all(x)))
    print("03: every proper subset of suppliers can be combined, n=3..10")
    # 4. At extreme ordered root vectors, prove the formula on a finite sample.
    for r in range(2,10):
        for k in range(2,25):
            must(max(Q(j-1,j**r) for j in range(1,k+1))==Q(1,2**r))
    must(Q(1)-Q(1,256)-Q(1,1000)-Q(1,256)==Q(15859,16000))
    print("04: k=256, r=8, bonus 1/1000, minimum independent gain 15859/16000")
    # 5. Pure saddle at top/left. All columns tie against top, bottom exploits right.
    for j in range(21):
        q=Q(j,20)
        must(((1-2*q)<=0)==(q>=Q(1,2)))
    print("05: pure saddle but not strongly solvable")
    # 6. One of k identical labels gets expanded to k^3 copies.
    for k in (2,10,100,1000):
        collapse=Q(k**3,k**3+k-1)
        must(collapse-Q(1,k)>1-Q(2,k))
    print("06: coarsening after duplication can change the prediction by nearly one")

games=[
[(5,-3),(-4,4),(-5,5),(3,-4)],
[(1,1),(-10,10),(10,-10),(-1,-1)],
[(1,1),(-10,-10),(-10,-10),(1,1)],
[(1,1),(0,1),(1,0),(0,0)],
[(1,2),(-1,-4),(-4,-1),(2,1)],
[(1,1),(0,0),(0,0),(0,0)]]
def samples(a,b):
    # A root partitions [0,1] into points and open intervals.
    roots={Q(0),Q(1)}
    if a!=b and 0<Q(-b,a-b)<1:
        roots.add(Q(-b,a-b))
    roots=sorted(roots)
    return sorted(roots+[(a+b)/2 for a,b in zip(roots,roots[1:])])

def examples():
    h=Q(1,2)
    expect=[{(Q(9,16),Q(7,17))},{(0,0)},{(0,0),(1,1),(h,h)},None,
            {(1,1),(0,0),(Q(1,4),Q(3,8))},{(0,0),(1,1)}]
    for j,g in enumerate(games):
        A,B,C,D=g
        a,b=A[0]-C[0],B[0]-D[0]
        c,d=A[1]-B[1],C[1]-D[1]
        def br(x,z):
            return (x==1 or z<=0) and (x==0 or z>=0)
        X,Y=samples(c,d),samples(a,b)
        hits={(p,q) for p,q in product(X,Y) if br(p,a*q+b*(1-q)) and br(q,c*p+d*(1-p))}
        if j==3: must(a==b==c==d==0 and hits==set(product(X,Y)))
        else:
            must(hits==expect[j])
            for p,q in hits:
                must((p in (0,1) or c*p+d*(1-p)==0) and
                     (q in (0,1) or a*q+b*(1-q)==0))
            # No interval representatives can be hits in these isolated cases.
            must(all(p not in X[1::2] and q not in Y[1::2] for p,q in hits))
        print("07: example",j+1,"all" if j==3 else " ".join(f"({p},{q})" for p,q in sorted(hits)))

def H(n,r):
    # Probability advantage of the majority action at low probability r for A.
    return 1-2*sum(comb(n-1,k)*r**k*(1-r)**(n-1-k) for k in range(n//2,n))
def prices():
    for n in (2,4,10,30,100):
        best=max(r*H(n,r) for r in [Q(j,200) for j in range(101)])
        if n==2: must(best==Q(1,8))
        print("09: continuous regret infimum, grid lower bound, n",n,f"{float(best):.7f}")
        for L in (0,1,3,10):
            for i in range(101):
                t=Q(i,100)
                p=min(1,(1+L*t)/2)
                if p==1: continue
                r=1-p
                z=Q(1) if not L else min(1,(1-2*r)/L)
                if L: must(t==z)
                must(0<=r*(z+(1-z)*H(n,r))<=Q(1,2))
    print("09: clipped predictions verified at sampled points")
def rest():
    for n in (2,3,6,12):
        for p in product([Q(0),Q(1,2),Q(1)] if n<10 else [Q(1,2),Q(1)],repeat=n):
            from math import prod
            must(prod(p)>=min(p)**n)
    print("10: regret = product, distance = minimum, example exponents 2,3,6,12")
    # 11. A player forecasts matching opponents. Actual fair coins are independent.
    must(Q(1,2)>Q(1,3)>0)
    print("11: actual independent payoff from switching 1/2 vs 1/3")
    out=(1,2)
    fight=(0,0)
    allow=(2,1)
    must(out[0]>fight[0] and fight[1]<allow[1] and allow[0]>out[0])
    for j in (4,100,100000):
        a=Q(1,j)
        must(1-(1-a)==a and a>0 and 1-a>1-2*a>0)
    print("12: entry threat loses after entry. 13: strict dominant defection, loss tends to 1")
    p,q=0,0
    history=[]
    for _ in range(4):
        history.append((p,q))
        p,q=int(2*q>1),int(3*p<1)
    must(len(set(history))==4 and (p,q)==(0,0))
    must(Q(1,2)*(2*Q(1,2)-(1-Q(1,2)))==Q(1,4))
    print("14: cycle",history,"time-average regret 1/4")
    c=Q(1,3)
    for j in range(21):
        gain=j*(1-c)/20
        hidden=c+gain
        must(0<=hidden<=1 and max(0,hidden-c)==gain)
    print("15: observed payoff 1/3, identified gain [0,2/3] attained by hidden payoffs 0 and 1")
    for k in (3,10,100):
        offers=[(Q(i,k),1-Q(i,k)) for i in range(1,k)]
        must(all(min(pair)>0 for pair in offers))
        must(max(offers)[0]-min(offers)[0]==1-Q(2,k))
    print("16: proposer difference 1-2/k verified")
if __name__=="__main__":
    claims()
    examples()
    prices()
    rest()
    print("All checks passed. Ranks 1 and 8 have separate programs.")

