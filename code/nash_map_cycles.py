"""Exact independent-player tests of Nash's 1951 adjustment map.

Uniqueness and the general family are not established by this program; the note
reports the three-player two-cycle as computed only.
All comparisons below are integer or Fraction comparisons. No simulation.
"""
from fractions import Fraction as Q

def adjust(x, v):
    assert sum(x) == 1 and min(x) >= 0
    earned = sum(a*b for a, b in zip(x, v))
    g = [max(Q(0), a-earned) for a in v]
    G = sum(g)
    t = tuple((a+d)/(1+G) for a,d in zip(x,g))
    assert sum(t) == 1 and min(t) >= 0
    # Holding the opponent distribution fixed, a nontrivial change is profitable.
    unilateral = sum(a*b for a,b in zip(t,v)) - earned
    assert unilateral*(1+G) == sum(d*d for d in g)
    assert (t == x) == (G == 0) == (max(v) == earned)
    return t, max(g), G, unilateral, earned

def distribution(m, p):
    return ((1-p)/m,)*m + (p/m,)*m

def inspect(k):
    m = k+2
    D = Q(k*k, (k-1)*m)
    c = 1-D
    assert 0 < c < D < 1
    p = Q(1,k)
    half = Q(1,2)
    R = Q(k-2, k+2)
    # x is common to all three roles. The random draws are independent.
    # Each player's payoff only uses the successor's action. Summing out
    # the third player's independent draw therefore gives a factor of one.
    laws = [distribution(m,t) for t in (p, 1-p, half)]
    roles = []
    denominator = (k-1)*m*m
    for role in (0,1,2):
        likes = role != 2
        baseline = c*Q(1 if likes else m-1, m)
        # Compute every pair payoff using integer numerators for speed.
        # Rows are indexed by bit*m + label, with labels 0,...,m-1.
        opposite = D+baseline
        assert c < opposite <= 1
        w = int(c*denominator)
        z = int(opposite*denominator)
        assert Q(w,denominator) == c and Q(z,denominator) == opposite
        vectors = [[],[],[]]
        seen = set()
        for a in range(2*m):
            row = tuple(z if a//m != b//m else
                        (w if ((a == b) == likes) else 0)
                        for b in range(2*m))
            assert 0 <= min(row) <= max(row) <= denominator
            assert row not in seen
            seen.add(row)
            sum0, sum1 = sum(row[:m]), sum(row[m:])
            for j, x in enumerate(laws):
                # All labels within a bit have the same probability.
                v = (x[0]*sum0 + x[m]*sum1)/denominator
                if k <= 12:
                    assert v == sum(b*y for b,y in zip(row,x))/denominator
                vectors[j].append(v)
        changes = [adjust(x,v) for x,v in zip(laws,vectors)]
        for j, target in enumerate((1,0,2)):
            new, regret, G, alone, current = changes[j]
            assert new == laws[target]
            assert regret == (R if j != 2 else 0)
            assert G == (k-2 if j != 2 else 0)
            assert (alone > 0) == (j != 2)
            assert current == changes[target][4]
        roles.append(changes)
    assert all(roles[i][0][0] == laws[1] and roles[i][1][0] == laws[0]
               for i in range(3))
    print(f"k={k}, actions per player={2*m}, payoff entries={3*(2*m)**2}")
    print(f"  Pr(bit 1): {p} -> {1-p} -> {p}. Regret={R} in both states.")
    print(f"  All roles: fixed at 1/2, gain if one alone updates={roles[0][0][3]}, simultaneous gain=0.")

def small():
    # Simpler, two-player mismatch game, pure payoffs 0 and 9/2.
    for p in (Q(1,3), Q(2,3)):
        t,r,g,u,v = adjust((1-p,p),(Q(9,2)*p,Q(9,2)*(1-p)))
        assert t == (p,1-p) and r == g == 1 and v == 2 and u == Q(1,2)
    print("Two-player example: 1/3 -> 2/3 -> 1/3. Regret 1 at both points.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Re-enable assertions for this test.")
    small()
    for k in (3,4,5,8,12,18,38,98,198,398):
        inspect(k)
    print("All exact cycle and fixed-point checks passed.")

