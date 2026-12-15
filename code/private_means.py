"""Exact checks for the private-means example. Python 3.10 or later, standard library only.
No trajectories are simulated. Each row is an exact limiting frequency.
"""
from fractions import Fraction as F
from itertools import product

H,L = 0,1
S = (H,L)


def check(test):
    if not test:
        raise ArithmeticError("failed frequency identity")


def coin(h):
    return (h,1-h)


def run(m):
    N = m**4+m**3+m**2+m+1
    U = m**4+m**2+1
    V = m*(m**2+1)
    D = (m**2+1)*(m+1)
    check(U+V==N)
    w = (F(U,N),F(V,N))
    # p is B's H probability and q is the target A H probability.
    p,q = F(m,m+1),F(1,m+1)
    x = ((F(1,U),F(m**2+1,U)),(F(D-1,D),F(m**3,D)))
    r = (F(1,m**3+1),F(m**2,m**2+1))
    v = (F(m,m**2+m+1),F(m**2+m+1,(m+1)**2))
    # A table indexed by (guess, outcome), conditional on individual class.
    P = [[[coin(p)[b]*coin(x[i][b])[a] for b in S] for a in S] for i in S]
    for i,a,b in product(S,repeat=3):
        check(0 < P[i][a][b] < 1)
        check(sum(P[i][a])==coin(r[i])[a])
        check(P[i][a][a]/sum(P[i][a])==v[i])
    for a,b in product(S,repeat=2):
        check(sum(w[i]*P[i][a][b] for i in S)==coin(q)[a]*coin(p)[b])
    for z in S:
        check(sum(w[i]*x[i][z] for i in S)==q)
    actual = sum(w[i]*v[i] for i in S)
    check(actual==p*q+(1-p)*(1-q)==F(2*m,(m+1)**2))
    regret = p-actual
    check(regret==F(m*(m-1),(m+1)**2))
    check(1-regret==F(3*m+1,(m+1)**2))
    # No common randomness version. Date is deterministic and the two
    # participants toss fresh private coins with these date-specific rates.
    rho = min(min(t,1-t) for row in x for t in row)/2
    y = [[(x[i][z]-rho*r[i])/(1-rho) for z in S] for i in S]
    b_rate = [(1-rho)*int(z==H)+rho*p for z in S]
    for z in S:
        check(all(0<a<1 for a in (b_rate[z],y[0][z],y[1][z])))
        check(sum(w[i]*y[i][z] for i in S)==q)
    for i,a,b in product(S,repeat=3):
        joint = sum(coin(p)[z]*coin(y[i][z])[a]*coin(b_rate[z])[b] for z in S)
        check(joint==P[i][a][b])
    print("m",m,"N",N,"B H",p,"A H",q,"private means",*v,"regret",regret)
    return regret


if __name__=="__main__":
    out = [run(m) for m in (2,3,5,10,100,1000)]
    check(out[0]==F(2,9) and out[-1]>F(997,1000))
    print("All exact checks passed, including the private-coin variant.")

