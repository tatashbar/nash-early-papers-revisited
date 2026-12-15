"""Exact certificate for the three individual security levels in the
Nash-Shapley poker game at ante a >= 4b, bet b > 0. Standard Python 3.9+.

Each player's plan is a byte. In each pair of bits, the lower bit is the
Low-card action and the higher bit is the High-card action. A one means
bet. Pairs in ascending order represent opening, calling immediately
after an opening, calling last after a fold, and calling last after a call.
All 256 plans are allowed, including folding High. Redundancy is harmless.

Normalize the bet to 1, put t = a/b = 4+h, h >= 0. The expected payoff
from any fixed plans is affine in h. Each proposed mixed strategy has
polynomial weights. For all opposing pure plans the polynomial slack
after clearing denominators has nonnegative coefficients in h.
"""
from itertools import product
from math import comb

DEALS = tuple(product((0,1), repeat=3))

def score(plans, i):
    """Return (c, d) such that 16*payoff_i = c + d*h at bet 1."""
    ca = cb = 0
    for cards in DEALS:
        p = plans[0] >> cards[0], plans[1] >> cards[1], plans[2] >> cards[2]
        if p[0] & 1:
            first = 0
        elif p[1] & 1:
            first = 1
        elif p[2] & 1:
            first = 2
        else:
            continue  # All antes returned
        second = (first+1) % 3
        last = (first+2) % 3
        active = [first]
        if p[second] & 4:
            active.append(second)
            if p[last] & 64:
                active.append(last)
        elif p[last] & 16:
            active.append(last)
        ca -= 2
        cb -= 2 * int(i in active)
        if i in active:
            rank = max(cards[x] for x in active)
            if cards[i] == rank:
                n = sum(cards[x] == rank for x in active)
                # Each share below has been multiplied by two to clear halves.
                ca += 6 // n
                cb += 2 * len(active) // n
    return 4*ca + cb, ca

def shift(p):
    """Input coefficients low to high in t. Output in h=t-4."""
    return tuple(sum(p[k]*comb(k,j)*4**(k-j) for k in range(j,len(p)))
                 for j in range(len(p)))

def check(i, names, weights, denominator, numerator, lower):
    """The proposed 16*value equals numerator(t)/denominator(t)."""
    weights = tuple(shift(w) for w in weights)
    d, n = shift(denominator), shift(numerator)
    assert d[0] > 0 and min(d) >= 0
    assert all(min(w) >= 0 for w in weights)
    assert len(names) == len(weights)
    for j in range(5):
        assert sum(w[j] for w in weights if j < len(w)) == (d[j] if j<len(d) else 0)
    counts = zeros = 0
    mins = [float('inf')]*5
    for opp in product(range(256), repeat=2 if lower else 1):
        s = [-x for x in n] + [0]*(5-len(n))
        for key,w in zip(names,weights):
            j, pair = (key,opp) if lower else (opp[0],key)
            plans = pair[:i]+(j,)+pair[i:]
            c, slope = score(plans, i)
            for k,m in enumerate(w):
                s[k] += m*c
                s[k+1] += m*slope
        if not lower:
            s = [-x for x in s]
        assert min(s) >= 0, (i+1,lower,opp,s)
        counts += 1
        zeros += int(not any(s))
        mins = list(map(min,mins,s))
    assert zeros > 0
    print('Player',i+1,'lower' if lower else 'upper',
          counts,'plans, coefficient minima',mins,', identical ties',zeros)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    # I. V1 = 0
    check(0,[255],[(1,)],(1,),(0,),True)
    check(0,[(236,235)],[(1,)],(1,),(0,),False)
    # II. V2 = -1/16
    check(1,[255],[(1,)],(1,),(-1,),True)
    check(1,[(169,235),(238,175),(238,174)],[(5,),(4,),(1,)],(10,),(-10,),False)
    # III. V3 = N/(16D)
    D = (0,2,0,3)
    N = (6,3,5,-4)
    y = (2,0,3)
    z = (2,2,-2,2)
    w = (2,5,4)
    check(2,[255,254,251,239,191],[(-8,-3,-8,4),y,y,z,w],
          tuple(2*x for x in D),tuple(2*x for x in N),True)
    check(2,[(174,234),(169,175),(171,168),(234,171)],
          [(-6,1,-8,3),(0,2,3),(0,-2,2),(6,1,3)],D,N,False)
    print('Exact security bounds agree for every ante >= 4 times the bet.')

