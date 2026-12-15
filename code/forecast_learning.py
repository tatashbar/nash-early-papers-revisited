"""Exact tests for the forecast and learning examples. No libraries beyond Python."""
from fractions import Fraction as F
from math import comb
from itertools import product


def example():
    # 1951 paper, Example 1, printed p. 291.
    game = (((5,-3), (-4,4)), ((-5,5), (3,-4)))
    p0,q0 = F(9,16), F(7,17)
    def values(p,q):
        return (tuple(q*row[0][0]+(1-q)*row[1][0] for row in game),
                tuple(p*game[0][j][1]+(1-p)*game[1][j][1] for j in range(2)))
    def loss(prob, pair):
        return max(pair)-prob*pair[0]-(1-prob)*pair[1]
    forecast=values(p0,q0)
    assert forecast==((F(-5,17),)*2,(F(1,2),)*2)
    assert loss(1,values(1,1)[1])==7
    assert loss(F(3,4),values(F(3,4),F(3,4))[1])==F(9,4)
    grid = sorted({F(j,64) for j in range(65)} | {p0,q0})
    for p,q in product(grid,repeat=2):
        rv,cv=values(p,q)
        assert rv[0]-rv[1]==17*q-7==17*(q-q0)
        assert cv[0]-cv[1]==9-16*p==-16*(p-p0)
        assert loss(p,forecast[0])==loss(q,forecast[1])==0
        truth=(p,q)==(p0,q0)
        assert (loss(p,rv)==loss(q,cv)==0)==truth
        assert ((rv,cv)==forecast)==truth
        assert (rv[0]==rv[1] and cv[0]==cv[1])==truth
    print("Nash Example 1:",len(grid)**2,"profiles. Forecast",p0,q0,
          "values",forecast[0][0],forecast[1][0],"max Column gain at (a,alpha)",7)


def worlds():
    # Exhaust all pure profiles and all unilateral pure deviations.
    actions=(range(2),range(3),range(3))
    for j in range(1,20):
        c=F(j,20)
        def pay(a,b,d):
            return ((0,c/2,1)[b] if a else c, int(b==d),int(b==d))
        strict=set()
        for x in product(*actions):
            ok=all(pay(*x)[i]>pay(*(x[:i]+(a,)+x[i+1:]))[i]
                   for i,A in enumerate(actions) for a in A if a!=x[i])
            if ok:
                strict.add(x)
        assert strict=={(0,0,0),(0,1,1),(1,2,2)}
        assert {pay(0,b,b) for b in range(3)}=={(c,1,1)}
        assert [pay(1,b,b)[0] for b in range(3)]==[0,c/2,1]
        assert all(abs(c/4-pay(1,b,b)[0])==c/4 for b in (0,1))
        for T in (1,2,3,4,5,8,16,100):
            high_loss=T*(1-c)
            zstar=high_loss/(c+high_loss)
            minimax=zstar*c
            assert minimax==(1-zstar)*high_loss
            # Each deterministic first-test time, followed by optimal actions.
            # Coordinates are regret in the low and high world, respectively.
            points=[(c,t*(1-c)) for t in range(T)] + [(0,high_loss)]
            assert points[0]==(c,0)
            # A least favorable prior provides the same lower bound for any mixture.
            assert all(zstar*x+(1-zstar)*y>=minimax for x,y in points)
            # Also enumerate every two-point lottery at its risk intersection, plus vertices.
            possible=[max(x,y) for x,y in points]
            for x,y in points:
                for u,v in points:
                    if x==0 or u!=0:
                        continue  # all test points have x=c; vertical edges cannot improve
                    denom=x-y-u+v
                    if denom:
                        w=(v-u)/denom
                        if 0<=w<=1:
                            assert w*x+(1-w)*u==w*y+(1-w)*v
                            possible.append(w*x+(1-w)*u)
            assert min(possible)==minimax
    print("Strict profiles and identical histories: 19 prices, 18 profiles per price.")
    print("Minimax information cost: 152 price/horizon cases, all first-test dates.")


def discount():
    def upper(low,c,high,d,r):
        return r*(high-c)/(1-d)-(1-r)*(c-low)
    low,c,high,d,r=F(1,4), F(1,2), F(3,4), F(9,10), F(1,20)
    assert upper(low,c,high,d,r)==F(-9,80)
    assert (1-r)*low+r*high==F(11,40)
    print("Reward to Test under prior:", F(11,40), "optimistic incremental value:", F(-9,80))
    for n in range(4,1004):
        e=F(1,n)
        l,c,h=e,2*e,1-e
        for d in (F(1,2), F(9,10), F(999,1000)):
            cap=(1-d)*(c-l)/((h-c)+(1-d)*(c-l))
            assert 0<cap<1 and upper(l,c,h,d,cap)==0
            assert upper(l,c,h,d,cap/2)<0
            assert h-c==1-3*e
    print("Discounted information bound: 3000 cases, loss at n=1003 =", 1-3*e)


def monitoring():
    # Compare the majority risk to the likelihood-overlap lower bound.
    for n in range(1,101):
        lo=[F(comb(n,k)*3**(n-k),4**n) for k in range(n+1)]
        hi=list(reversed(lo))
        rule=[F(int(2*k>n))+F(int(2*k==n),2) for k in range(n+1)]
        lerr=sum(a*r for a,r in zip(lo,rule))
        herr=sum(a*(1-r) for a,r in zip(hi,rule))
        assert sum(lo)==sum(hi)==1
        assert lerr==herr==sum(min(a,b) for a,b in zip(lo,hi))/2>0
        if n in (1,4,9,20):
            print("Full monitoring",n,"observations, minimax error",lerr)


def sampling():
    # At time t=j^2 this coin has rational probability; Y is held fixed.
    count=0
    for k,j,z in product(range(1,11), range(1,51), range(11)):
        pi,y=F(1,k*j),F(z,10)
        D1,D0=(1/pi-1)*y,-y
        assert pi*D1+(1-pi)*D0==0
        second=pi*D1**2+(1-pi)*D0**2
        assert second==y**2*(1/pi-1)<=k*j
        count+=1
    print("Mean-zero and second-moment identities:",count,"conditional cases.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    example()
    worlds()
    discount()
    monitoring()
    sampling()
    print("Exact tests passed. See written arguments for limits and unrestricted claims.")
