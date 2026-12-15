"""Exact checks for the even-player balance game. Python 3.9+, no dependencies.

Run with python balance_regret.py. The finite grids test the analytic proofs.
They do not certify the continuous optima or the local theorem's radius.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb


def counts(xs, q):
    """Numerators of count probabilities with denominator q**len(xs)."""
    a = [1]
    for x in xs:
        a.append(0)
        for j in range(len(a) - 1, 0, -1):
            a[j] = (q - x) * a[j] + x * a[j - 1]
        a[0] *= q - x
    return a


def evaluate(xs, q):
    n = len(xs)
    assert n % 2 == 0 and all(0 <= x <= q for x in xs)
    m = n // 2
    w = counts(xs, q)[m]
    r = 0
    for i, x in enumerate(xs):
        if i and x == xs[i-1]:
            continue
        a = counts(xs[:i] + xs[i+1:], q)
        r = max(r, q * max(a[m-1], a[m]) - w)
    return F(w, q**n), F(r, q**n)


def split(n, d):
    """Return B(d) and (1-d) B'(d)/n via a polynomial independent of counts."""
    m = n // 2
    # Expand the integral average of (cos(t)^2 + d^2 sin(t)^2)^m.
    c = [F(comb(2*j, j)*comb(2*(m-j), m-j), 4**m) for j in range(m+1)]
    b = sum(a*d**(2*j) for j, a in enumerate(c))
    bp = sum(2*j*c[j]*d**(2*j-1) for j in range(1, m+1))
    return b, (1-d)*bp/n


def staircase(n, d):
    m = n // 2
    if d == 1:
        return F(1)
    t = min([n] + [s for s in range(m+1, n) if F(m, s) <= d])
    return comb(t, m)*F(m, t)**m*F(t-m, t)**(t-m)


def check_grid(n, q):
    bound = [split(n, F(j, q)) for j in range(q+1)]
    exact = [staircase(n, F(j, q)) for j in range(q+1)]
    total = outside = 0
    for xs in combinations_with_replacement(range(q+1), n):
        total += 1
        j = xs[-1] - xs[0]
        w, r = evaluate(xs, q)
        if not r:
            assert w <= exact[j], (xs, w, r)
        if 3*j <= q or n == 4:
            assert w <= bound[j][0], (xs, w, r)
        elif w > bound[j][0]:
            outside += 1
    assert total == comb(n+q, n)
    print(f"n={n}, denominator={q}: {total:,} profiles up to permutations. "
          f"Violations of the conjectured extension outside the proved range: {outside}")
    return total


def witnesses(n):
    m = n // 2
    for j in range(25):
        d = F(j, 24)
        xs = (24-j,)*m + (24+j,)*m
        assert evaluate(xs, 48) == split(n, d)
    for t in range(m, n+1):
        xs = (0,)*(n-t) + (m,)*t
        d = F(m, t) if t != n else F(0)
        assert evaluate(xs, t) == (staircase(n, d), 0)
        if t < n:
            assert staircase(n, d) > staircase(n, F(m, t+1))
    # All positive-payoff support types, including both kinds of pure players.
    for a in range(m):
        for b in range(m):
            t = n-a-b
            xs = (0,)*a + (m-b,)*t + (t,)*b
            w, r = evaluate(xs, t)
            assert w > 0 and r == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for n in range(2, 22, 2):
        witnesses(n)
    print("Split and equilibrium witnesses passed for even n from 2 through 20.")
    for n in (4, 6, 10, 20, 100):
        b, r = split(n, F(1, 3))
        print(f"n={n:3}  B(0)={float(split(n,F(0))[0]):.8f}  "
              f"B(1/3)={float(b):.8f}  r(1/3)={float(r):.8f}")
    assert split(4, F(1, 3)) == (F(11, 27), F(1, 27))
    total = sum(check_grid(n, q) for n, q in [(4, 24), (6, 12), (8, 9), (10, 6)])
    print(f"All assertions passed for {total:,} grid profiles.")

