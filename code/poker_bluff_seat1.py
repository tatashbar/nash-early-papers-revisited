"""Reproduce the Nash and Shapley poker checks with Python 3.9+.
No external packages. Payoffs use integers or fractions. There are 256
full decision tables per player, including redundant unreachable entries.
No communication during play. Players 1 and 2 can coordinate before play.
"""
from fractions import Fraction as F
from itertools import product

# Bits 0/1 = open when no earlier bet (low/high), 2/3 = first to
# respond, 4/5 = last to respond after a fold, 6/7 = last after a call.
# Player 3's situation is PP, PB, BP, BB respectively.
DEALS = list(product(range(2), repeat=3))
PLANS = range(256)
HIGH = 170  # bet only on a high card in every situation
ALL = 255

def settle(cards, tables, ante=2, bet=2):
    def act(i, event):
        return tables[i] >> (2*event + cards[i]) & 1
    for first in range(3):
        if act(first,0):
            break
    else:
        return (0,0,0)
    second, last = (first+1)%3, (first+2)%3
    active = [first]
    call = act(second,1)
    if call:
        active.append(second)
    if act(last,2+call):
        active.append(last)
    top = max(cards[i] for i in active)
    winners = [i for i in active if cards[i]==top]
    pot = 3*ante + len(active)*bet
    share = pot//len(winners) if pot%len(winners)==0 else F(pot,len(winners))
    net = tuple(-ante - bet*(i in active) + share*(i in winners) for i in range(3))
    assert sum(net)==0
    return net

def third_index(cards,t1,t2):
    r,s,t = cards
    if (t1>>r)&1:
        h = 2 + ((t2>>(2+s))&1)
    else:
        h = (t2>>s)&1
    return 2*h+t

def coefficients(t1,t2):
    # Eight times III's expectation is c + sum(a_j * prob_of_bet_j).
    c, a = 0,[0]*8
    for deal in DEALS:
        j = third_index(deal,t1,t2)
        lo = settle(deal,(t1,t2,0))[2]
        hi = settle(deal,(t1,t2,ALL))[2]
        c += lo
        a[j] += hi-lo
    return (c,*a)

def inspect_coalition():
    # With high always betting, only low bet probabilities x after PP
    # and 1/4 after PB are nonzero. Write every payoff (b + m*x)/32.
    lines = set()
    coeff = set()
    for i,j in product(PLANS,repeat=2):
        row = coefficients(i,j)
        coeff.add(row)
        c, *a = row
        lines.add((4*(c+sum(a[1::2]))+a[2],4*a[0]))
    print('Joint tables:',256**2, 'coefficient rows:', len(coeff), 'payoff lines:',len(lines))
    lower = max([F(0)] + [F(1-b,m) for b,m in lines if m>0])
    upper = min([F(1)] + [F(1-b,m) for b,m in lines if m<0])
    assert all(b>=1 for b,m in lines if not m)
    assert (lower,upper)==(F(3,16),F(9,16))
    for x in [F(0),lower,F(1,2),upper,F(2,3),F(1)]:
        print('x =',x,'worst payoff:',min((b+m*x)/32 for b,m in lines))
    print('Guaranteed interval:',lower,upper)
    print('Necessary lower/upper witness per-deal returns at x = 0,1')
    for i,j in [(HIGH,HIGH),(HIGH-1,HIGH)]:
        for x in (0,1):
            returns = []
            for d in DEALS:
                a = settle(d,(i,j,HIGH+x))[2]
                b = settle(d,(i,j,HIGH+x+4))[2]
                returns.append(F(3*a+b,4))
            print(i,j,x,*(str(f) for f in returns))
    # Coalition caps III at 1/32. I opens high with probability 3/4,
    # never low. II opens both. Later calls are high-only.
    A = coefficients(HIGH,HIGH+1)
    B = coefficients(HIGH-2,HIGH+1)
    s = [3*m+n for m,n in zip(A,B)]
    print('Cap and two components:',s,A,B)
    assert s[0]+sum(max(0,v) for v in s[1:])==1
    assert max(sum(3*settle(d,(HIGH,HIGH+1,t))[2] +
                   settle(d,(HIGH-2,HIGH+1,t))[2] for d in DEALS)
               for t in PLANS)==1

    # When the cap binds the only free bits are opening low, opening
    # high, and calling low after PB. Equalize A and B to get 1/4
    # for the last of these. For each row, 32V-1=b+m*x+n*y.
    assert s==[-64,0,0,0,50,-6,9,-6,6]
    assert A==(-16,0,0,1,11,-2,3,-2,2)
    assert B==(-16,0,0,-3,17,0,0,0,0)
    constraints = {(4*c+4*sum(a[3::2])+a[2]-1,4*a[0],4*a[1]) for c,*a in coeff}
    corners = [(F(3,16),F(1)),(F(9,16),F(1)),(F(21,40),F(17,20)),(F(27,80),F(17,20))]
    assert {(-19,16,16),(-17,0,20),(5,-16,4)} <= constraints
    for x,y in corners:
        assert min(b+m*x+n*y for b,m,n in constraints)==0
    print('All four vertices guarantee the value for seat III.')

def total(i,j,k,seat,ante=2):
    # Bet = 2. The return therefore equals 16 times expected
    # payoff measured in bets (or 8 times expected chips).
    return sum(settle(d,(i,j,k),ante,2)[seat] for d in DEALS)

def first_player():
    # Opponents' cap: II opens only high, III always opens high and
    # opens low 2/3 of the time, all calls high-only.
    cap = [total(i,170,170,0)+2*total(i,170,171,0) for i in PLANS]
    assert max(cap)==-4
    # Only four distinct reduced best plans, including arbitrary
    # unreachable high calls when opening high.
    def reduced(i):
        return i & (3 | (0 if i&1 else 84) | (0 if i&2 else 168))
    assert {reduced(i) for i in PLANS if cap[i]==-4}=={2,6,168,172}
    observed=set()
    for j,k in product(PLANS,repeat=2):
        u,v,w = [total(i,j,k,0) for i in [168,170,172]]
        observed.add((u,v,w))
        assert u+2*v>=-4
        assert 6*u+19*v+2*w>=-36
    assert {(-4,0,-6),(0,-2,1),(1,-2,-2)}<=observed
    print('Seat I security value -1/6. Both endpoints verified.')

def high_ante():
    a = 8  # four bets
    assert total(254,255,191,1,a)==-1
    assert total(255,255,255,1,a)==0
    assert [(d,settle(d,(254,255,191),a)[1]-settle(d,(255,255,255),a)[1])
            for d in DEALS if settle(d,(254,255,191),a)[1]!=settle(d,(255,255,255),a)[1]]==[((1,1,0),-1)]
    # The value of a guaranteed payoff can differ from equilibrium.
    for seat in range(3):
        def deviating(t):
            plans = [255]*3
            plans[seat] = t
            return [total(*plans,seat,w) for w in (8,10)]
        for t in PLANS:
            u,v=deviating(t)
            assert u<=0 and v<=u
    # Off-path recoding under section 5.
    assert total(171,174,234,0,a)==0
    assert total(170,174,234,0,a)==6
    # Upper certificate. For every P2 table at least one pure opponent
    # pair is no better than the weighted average.
    opposing = [(169,235,5),(238,175,4),(238,174,1)]
    for j in PLANS:
        u,v = [sum(w*total(i,j,k,1,ante) for i,k,w in opposing)
               for ante in (8,10)]
        assert u<=-10 and v<=u
    # Lower certificate for calling every time. The payoff is affine
    # in the ante. It suffices to check value and slope.
    for i,k in product(PLANS,repeat=2):
        u,v=[total(i,255,k,1,ante) for ante in (8,10)]
        assert u>=-1 and v>=u
    print('Seat II, ante at least 4 bets: security value -1/16 of a bet.')
    print('All-bet equilibrium and off-path example verified.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    inspect_coalition()
    first_player()
    high_ante()
    print('All exact checks passed.')

