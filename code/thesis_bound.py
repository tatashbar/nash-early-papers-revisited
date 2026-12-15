"""Adversarial tests of all three proof mechanisms, using exact arithmetic."""
from fractions import Fraction as Q
from itertools import product

def rows(total, n):
    if n == 1:
        yield (total,)
    else:
        for a in range(total+1):
            for t in rows(total-a, n-1):
                yield (a,)+t

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def local(n, denom):
    # Fix opponents at their old independent distributions. v now lists all
    # unilateral pure returns. Any such vector is realized by a table which
    # pays v[a] for action a against every possible combination of opponents.
    grid = [tuple(Q(t,denom) for t in y) for y in rows(denom,n)]
    totals = [0]*5
    for v in product((-3,0,1,5),repeat=n):
        best = max(v)
        top = [j for j in range(n) if v[j] == best]
        b = tuple(Q(int(j in top),len(top)) for j in range(n))
        assert dot(b,v) == best
        for x in grid:
            u = dot(x,v)
            R = best-u
            assert R >= 0
            uses_only_top = all(not t or i in top for i,t in enumerate(x))
            assert (R == 0) == uses_only_top
            g = tuple(max(Q(0),val-u) for val in v)
            G = sum(g)
            t = tuple((q+r)/(1+G) for q,r in zip(x,g))
            assert sum(t) == 1 and min(t) >= 0
            assert (x == t) == (R == 0)
            assert any(p>0 and h==0 for p,h in zip(x,g))
            J = dot(t,v)-u
            assert (1+G)*J == dot(g,g)
            # Different amounts of the two adjustments cannot cancel.
            for theta in (Q(0),Q(1,3),Q(1)):
                z = tuple((1-theta)*a + theta*c for a,c in zip(b,t))
                gap = dot(z,v)-u
                assert gap == (1-theta)*R + theta*J
                assert (gap>0) == (R>0)
            totals[0] += 1
            totals[1] += int(R==0)
            totals[2] += int(0 in x)
            totals[3] += int(len(top)>1)
            totals[4] += int(any(p==0 and h>0 for p,h in zip(x,g)))
    print(f"m={n}, tested={totals[0]}, fixed={totals[1]}, boundary={totals[2]}, ties at top={totals[3]}, unused gains={totals[4]}")
    return totals[0]

def thesis():
    # m = root^2 keeps every coefficient rational. The proof in the note works
    # for every integer m, including non-squares. Test extremizers and grids.
    tests = 0
    for root in (1,2,3,4,5,8):
        m = root*root
        c = Q(1,root+1)
        for lam in (1,2,11,97):
            gap = (1-c)/lam
            for drop in (Q(0),gap,Q(1,2*lam),Q(1,lam),Q(5,lam)):
                v = (Q(0),)+(-drop,)*(m-1)
                w = tuple(max(0,1-lam*(max(v)-a)) for a in v)
                W = sum(w)
                x = tuple(Q(z,W) for z in w)
                regret = max(v) - dot(x,v)
                slack = sum((a-c)**2 for a in w[1:])
                assert dot(w,w) - 2*c*W == slack
                assert lam*regret == 1-2*c-slack/W
                assert regret <= Q(root-1,(root+1)*lam)
                if drop == gap:
                    assert regret == Q(root-1,(root+1)*lam)
                tests += 1
    print(f"Thesis tests={tests}, sharp bound attained for every size and scale tested.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Re-enable assertions for this test.")
    total = sum(local(m,d) for m,d in ((1,1),(2,6),(3,6),(4,4)))
    print(f"Local distribution and payoff pairs={total}. Interpolation checks={total*3}.")
    thesis()
    print("All proof checks passed.")

