"""Exact checks for the bargaining threat example. Standard Python 3.9+.
The compact-space result is argued in the note (Section 12.1), not here. Finite truncations
test the formulas but do not establish the infinite-limit statements.
"""
from fractions import Fraction as F
from itertools import product

def coordinate(rank):
    return F(1, rank) if rank else F(0)

def win(i, j):
    return F(1) if i > j else F(1,2) if i == j else F(0)

def direct(i, j):
    x, y = coordinate(i), coordinate(j)
    u, v = int(i==0), int(j==0)
    return (2-x-y+4*(u+v)-2*u*v+4*win(i,j))/24

def negotiated(i, j):
    return (1+direct(i,j)-direct(j,i))/2

def test_threat():
    ranks = range(51)
    for i,j in product(ranks,repeat=2):
        a,b = direct(i,j), direct(j,i)
        assert min(a,b)>=0 and a+b<=F(5,6)
        if i:
            assert direct(0,j)-a >= F(1,24*i)
        assert negotiated(i,j)==F(5,12)+win(i,j)/6
        assert negotiated(i,j)+negotiated(j,i)==1
    print("2,601 pure pairs passed the feasibility, dominance and bargaining checks.")
    for k in (1,2,4,8,16,32):
        assert negotiated(k,k)==negotiated(0,0)==F(1,2)
        assert all(negotiated(k,j)>F(1,2) and negotiated(j,k)<F(1,2)
                   for j in range(k))
        # Against an infinite geometric rival, sum the finite winning
        # ranks and the tie. All larger ranks give zero win score.
        score=sum(win(k,j)*F(1,2**j) for j in range(1,k+1))
        q=F(5,12)+score/6
        assert F(7,12)-q==F(1,2**(k+2))
        print(f"Highest rank {k}: truncated equilibrium ({k},{k}), "
              f"gap to supremum against geometric rival {F(7,12)-q}.")
    print("At limiting rank (0,0), next positive rank improves by",
          negotiated(1,0)-negotiated(0,0))

def test_corner():
    # For a fixed first row three distinct disagreement points can
    # all be best replies on a cornered feasible frontier.
    count=0
    for i in range(21):
        for j in range(21-i):
            x,y=F(i,40),F(j,40)
            a,b=1-y,1-x
            alpha,beta=(2*a-b)/3,(2*b-a)/3
            assert min(alpha,beta)>=0
            assert (2*alpha+beta,alpha+2*beta)==(a,b)
            count+=1
    print(f"Corner example: {count} tested mixtures have supporting gradients.")

def test_recode():
    # At the all-bet profile a player with Low does best by entering
    # at a>=4b. In the recoded profile, changing only the initial bet
    # with Low to a pass lets LLL retrieve the antes.
    for a,b in [(4,1),(5,1),(8,2),(11,2),(100,1)]:
        original=F(-3*(a+b),4)
        assert original>-a
        new=F(-3*a,4)
        assert (new-original)/2==F(3*b,8)
        assert 16*(original-new)/2==-6*b
    print("Canonical re-encoding: gain = 3b/8, discriminant = -6b.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by running without -O.")
    test_threat()
    test_corner()
    test_recode()
    print("Supplementary checks passed.")

