"""Exact finite checks for the weak-conformity examples.
Python 3.10+ with the standard library only. All comparisons use fractions.
The action order is H,T,S. Seat 0 wants to match, seat 1 to mismatch.
"""
from itertools import product
from fractions import Fraction as F

H,T,S = range(3)
acts = (H,T,S)
one,half,zero = F(1),F(1,2),F(0)
def check(b,msg):
    if not b:
        raise ArithmeticError(msg)
def payoff(i,a,b,d):
    if a==S:
        return one if b==S else half+d
    return F(int(b!=S and (a^b)==i))
def vector(i,opp,d):
    return tuple(sum(opp[b]*payoff(i,a,b,d) for b in acts) for a in acts)
def tv(p,q):
    return sum(abs(x-y) for x,y in zip(p,q))/2
def point(a):
    return tuple(F(j==a) for j in acts)
def posterior(i,a,q,h):
    p=list(q)
    if a!=S:
        p[a^i]+=h
        p[1-(a^i)]-=h
    return tuple(p)
def prodlaw(p,q):
    return tuple(p[i]*q[j] for i,j in product(acts,repeat=2))
def inspect(d,show=False):
    check(0<d<F(1,5),'domain')
    r=(1-d)/2
    q=(r,r,d)
    joint=prodlaw(q,q)
    check(tv(joint,prodlaw(point(S),point(S)))==1-d*d,'joint TV')
    priors=[]
    for i in (0,1):
        check(vector(i,point(S),d)==(0,0,1),'strict Nash margin')
        # Checking the pure columns proves the affine gain formula by linearity.
        for j in acts:
            p=point(j)
            u=vector(i,p,d)
            for a in (H,T):
                check(u[a]-u[S]==p[a^i]-half-d-(half-d)*p[S],'binary advantage')
        bs=[posterior(i,a,q,2*d) for a in acts]
        check(all(min(b)>0 and sum(b)==1 for b in bs),'full support')
        check(tuple(sum(q[a]*bs[a][j] for a in acts) for j in acts)==q,'mean beliefs')
        # Write both subjective priors in the same (row, column) order.
        prior=tuple((q[a]*bs[a][b] if i==0 else q[b]*bs[b][a])
                    for a,b in product(acts,repeat=2))
        check(tv(prior,joint)==2*d*(1-d),'prior distance')
        check(max(abs(x/y-1) for x,y in zip(prior,joint))==4*d/(1-d),'relative error')
        priors.append(prior)
        u=vector(i,q,d)
        actual=sum(q[a]*u[a] for a in acts)
        check(u==(r,r,half+3*d/2-d*d),'true payoffs')
        check(actual==r+d*(2*d-d*d),'average payoff')
        own=0
        for a in acts:
            v=vector(i,bs[a],d)
            expect=d*d if a!=S else 2*d-d*d
            check(v[a]-max(v[j] for j in acts if j!=a)==expect,'strict subjective optimum')
            check(tv(bs[a],q)==(0 if a==S else 2*d),'posterior distance')
            own+=q[a]*v[a]
            if show:
                print('Row' if i==0 else 'Column','HTS'[a], 'beliefs',*(str(x) for x in bs[a]),
                      'strict margin',expect)
        optimism=own-actual
        info=own-max(u)
        regret=max(u)-actual
        check(optimism==2*d*(1-d) and info==(1-d)*d*d,'decomposition')
        check(optimism-info==regret==(1-d)*(2*d-d*d),'actual regret')
        check(regret/optimism==1-d/2,'near equality')
        # Boundary of the universal posterior error result. No S population.
        z=(half,half,zero)
        for a in (H,T):
            for h in (d/2,d,2*d):
                b=posterior(i,a,z,h)
                v=vector(i,b,d)
                check(v[a]-v[S]==h-d and v[a]>v[1-a],'boundary cases')
        # All pure actions survive one round, and hence every round.
        for a in acts:
            b=point(S if a==S else a^i)
            v=vector(i,b,d)
            check(v[a]>max(v[j] for j in acts if j!=a),'rationality witness')
    check(tv(*priors)==4*d*(1-d),'distinct priors')
    # The posterior bias makes row overestimate agreement while column overestimates disagreement.
    check(priors[0][0]>joint[0]>priors[1][0],'opposite prior tilts')
    if show:
        print('d',d,'probability both S',d*d,'distance from Nash',1-d*d)
        print('Payoff',actual,'best fixed payoff',max(u),'actual regret',regret)
        print('Optimism',optimism,'subjective information value',info)
        print('Each subjective prior versus actual TV',tv(priors[0],joint))
        print('TV between subjective priors',tv(*priors))
def exhaustive():
    # Pure response implications forming an impossible directed cycle
    # if d>eta or if d=eta with strict optimization.
    nodes=[(0,H),(1,H),(0,T),(1,T)]
    count=0
    for bits in product([False,True],repeat=4):
        chosen={nodes[j] for j,b in enumerate(bits) if b}
        targets={(1-i,a^i) for i,a in chosen}
        if targets<=chosen and all(sum(j==i for j,a in targets)<=1 for i in [0,1]):
            check(not chosen,'nonempty cycle without a double majority')
            count+=1
    check(count==1,'cycle certificate')
    print('Threshold logic checked on all 16 binary support patterns.')
if __name__=='__main__':
    inspect(F(1,100),True)
    for k in range(6,1006):
        inspect(F(1,k))
    exhaustive()
    print('All 1000 rational d=1/k cases passed, k=6..1005.')
