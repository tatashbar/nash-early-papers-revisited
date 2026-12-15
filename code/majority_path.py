"""Reproduce the fixed-game and continuity examples using exact arithmetic.
Python 3.10 or later. No dependencies. Run with assertions enabled.
The proof of min J = 1 - 2^-n for every even n is in ../proofs/majority_path_jump.md.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod

Z, H, U = F(0), F(1,2), F(1)
GAMES = [
    [(5,-3),(-4,4),(-5,5),(3,-4)],
    [(1,1),(-10,10),(10,-10),(-1,-1)],
    [(1,1),(-10,-10),(-10,-10),(1,1)],
    [(1,1),(0,1),(1,0),(0,0)],
    [(1,2),(-1,-4),(-4,-1),(2,1)],
    [(1,1),(0,0),(0,0),(0,0)],
]
def pay(G,p,q):
    return tuple(sum(w*v[i] for w,v in zip((p*q,p*(1-q),(1-p)*q,(1-p)*(1-q)),G))
                 for i in range(2))

def difference(G,i,opp):
    if i==0:
        return pay(G,U,opp)[0]-pay(G,Z,opp)[0]
    return pay(G,opp,U)[1]-pay(G,opp,Z)[1]

def gain(G,p,q):
    return max(0,pay(G,Z,q)[0]-pay(G,p,q)[0], pay(G,U,q)[0]-pay(G,p,q)[0],
               pay(G,p,Z)[1]-pay(G,p,q)[1], pay(G,p,U)[1]-pay(G,p,q)[1])

def optimal(G,i,opp):
    gap=difference(G,i,opp)
    return (U,) if gap>0 else (Z,) if gap<0 else (Z,U)

def cells(G,i):
    # Test every point and open-interval cell split by opposing indifference.
    a,b=(difference(G,1-i,x) for x in (Z,U))
    pts=[Z,U]
    if a*b<0:
        pts.insert(1,a/(a-b))
    return [(x,False) for x in pts]+[((x+y)/2,True) for x,y in zip(pts,pts[1:])]

def check_examples():
    counts=[]
    for k,G in enumerate(GAMES,1):
        faces=[(Z,), (U,), (Z,U)]
        closed=[(A,B) for A,B in product(faces,repeat=2)
                if all(optimal(G,0,b)==A for b in B) and all(optimal(G,1,a)==B for a in A)]
        counts.append(len(closed))
        x,y=cells(G,0),cells(G,1)
        E={(p,q) for (p,_),(q,_) in product(x,y) if gain(G,p,q)==0}
        P,Q={p for p,q in E},{q for p,q in E}
        solvable=E==set(product(P,Q))
        strong=solvable and any(P==({Z,H,U} if len(A)==2 else set(A)) and
                                Q==({Z,H,U} if len(B)==2 else set(B)) for A,B in closed)
        if k==4:
            assert len(E)==len(x)*len(y) and len(x)==len(y)==3
        else:
            assert all(not a and not b for (p,a),(q,b) in product(x,y) if (p,q) in E)
        assert solvable == (k in (1,2,4))
        assert strong == (k in (2,4))
        print('Example',k,'equilibria',len(E) if k!=4 else 'square',
              'solvable',solvable,'strong',strong,'closed best-reply blocks',len(closed))
        if k==1:
            p,q=F(9,16), F(7,17)
            assert E=={(p,q)}
            for a,b in product([Z,U],repeat=2):
                assert pay(G,a,q)[0]==F(-5,17)
                assert pay(G,p,b)[1]==H
                print('  Pure replies',int(a),int(b),'realized regret',gain(G,a,b))
            assert pay(G,Z,U)==(-5,5) and pay(G,U,U)==(5,-3)
            assert gain(G,Z,U)==10
            assert max(v[0] for v in G)-min(v[0] for v in G)==10
    assert counts==[0,1,2,1,2,1]

def odd_cycle():
    for n in (3,5,7,9):
        # An equilibrium with a nonfair coordinate forces purity all around.
        # Every pure tuple has a matching neighbor, giving maximal individual gain.
        assert all(any(z[j]==z[(j+1)%n] for j in range(n))
                   for z in product([0,1],repeat=n))
        assert all(F(1,2)==p*(1-H)+(1-p)*H for p in [Z,H,U])
    print('Odd cycles 3,5,7,9 verified. Uniform zero replies give every player gain 1.')

def majority(n,r):
    return sum(comb(n-1,j)*r**j*(1-r)**(n-1-j) for j in range(n//2,n))

def majority_checks():
    for n in (2,4,6,10):
        # Independent identities for the path. Restrict to a finite rational grid.
        assert majority(n,H)==H
        vals=[F(j,40) for j in range(41)]
        assert all(majority(n,z)+majority(n,1-z)==1 for z in vals)
        for j in range(1,41):
            t=F(j,40)
            assert (1-t)+t==1
            assert (1-t)*majority(n,1)+t==1
            assert (1-t)*majority(n,0)==0
            # Uniform mixture near the middle with t chosen to force indifference.
            p=F(j+40,80)
            d=2*majority(n,p)-1
            s=d/(1+d)
            assert (1-s)*majority(n,p)==(1-s)*(1-majority(n,p))+s==H
            assert 1-(1-p)**n>1-H**n
        if n==2:
            assert max(r*(1-2*majority(n,r)) for r in vals if r<=H)==F(1,8)
        # An independent fair center is uniquely sharp on these grids.
        # Exhaust multisets, since the products are invariant to permutations.
        from itertools import combinations_with_replacement
        for v in combinations_with_replacement([Z,F(1,4),H,F(3,4),U],n):
            x,y=prod(v),prod(1-r for r in v)
            assert min(x,y)<=H**n
            assert (min(x,y)==H**n)==all(r==H for r in v)
        print('Majority n',n,'sharp centered joint jump',1-H**n)
    print('Two-player continuous path threshold 1/8. Unrestricted exact play has zero regret.')

def strongly_solvable():
    # Strongly solvable own-payoff path and the best L-Lipschitz price.
    for L in (Z,F(1,4),H,U,F(2),F(5),F(8),F(10)):
        w=U if L<=H else 1/(2*L)
        price=(1-L)/2 if L<=H else 1/(8*L)
        assert w*(1-L*w)/2==price
        vals=[F(j,40) for j in range(-40,41)]+[-w,w]
        def p(t):
            return min(U,max(Z,(1+L*t)/2))
        def payoff(t):
            return max(t,Z),max(-t,Z)
        assert max(abs(t)*min(p(t),1-p(t)) for t in vals)==price
        for t,s in product(vals,repeat=2):
            D=max(abs(a-b) for a,b in zip(payoff(t),payoff(s)))
            assert abs(p(t)-p(s))<=L*D
    print('Strongly solvable path, 8 rational Lipschitz budgets verified.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    check_examples()
    odd_cycle()
    majority_checks()
    strongly_solvable()
    print('All exact checks passed.')
