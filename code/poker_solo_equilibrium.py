"""Exact checks of Nash (1951), Non-Cooperative Games, pp. 290-294 (three-person poker).
Python 3.9 or later. Standard library only. Run with python poker_solo_equilibrium.py.
All tests are exact in Q(sqrt(321)). Decimals are for reporting only.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import sqrt

@dataclass(frozen=True)
class Q:
    """x + y*sqrt(321)"""
    x: F = F(0)
    y: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, 'x', F(self.x))
        object.__setattr__(self, 'y', F(self.y))

    def __add__(self, t):
        t = asq(t)
        return Q(self.x+t.x, self.y+t.y)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.x, -self.y)

    def __sub__(self, t):
        return self + (-asq(t))

    def __rsub__(self, t):
        return asq(t) + (-self)

    def __mul__(self, t):
        t = asq(t)
        return Q(self.x*t.x + 321*self.y*t.y, self.x*t.y+self.y*t.x)

    __rmul__ = __mul__

    def __truediv__(self, t):
        t = asq(t)
        d = t.x*t.x - 321*t.y*t.y
        return self * Q(t.x/d, -t.y/d)

    def sign(self):
        if not self.y:
            return (self.x > 0) - (self.x < 0)
        if self.y < 0:
            return -(-self).sign()
        return 1 if self.x >= 0 or 321*self.y*self.y > self.x*self.x else -1

    def __float__(self):
        return float(self.x) + float(self.y)*sqrt(321)

def asq(t):
    return t if isinstance(t,Q) else Q(t)

ZERO, ONE = Q(), Q(1)
a = (21-Q(0,1))/10
d = (5-2*a)/(5+a)
e = (4*a-1)/(5+a)
h = (5*a+1)/4
assert 5*a*a-21*a+6 == ZERO
assert all(p.sign()>0 and (1-p).sign()>0 for p in (a,d,e,h,1-d-e,d-e))

# A plan is 8 bits. Bit 2*event+rank is the decision (0 pass, 1 bet).
# event 0: no one opened. 1: directly after an opener. 2/3: last
# after an opener and a fold/call. rank 0 low, 1 high. In the latter
# three cases the seat and event determine the full public history.
def plan(low, high):
    return low + 2*high + 8 + 32 + 128

def profile(t):
    # Player II's decisions if first to open on low or high are mutually
    # exclusive contingencies. t is the weight on opening on both.
    ans = [
        [(plan(0,0),1-a), (plan(0,1),a)],
        [(plan(0,0),1-d-e+t), (plan(0,1),d-t), (plan(1,0),e-t), (plan(1,1),t)],
        [(plan(0,1),1-h), (plan(1,1),h)]
    ]
    for dist in ans:
        assert sum(w for _,w in dist)==ONE and all(w.sign()>=0 for _,w in dist)
    return ans

DEALS = list(product((0,1), repeat=3))

def payoff(plans, cards):
    def bet(seat, event):
        return (plans[seat] >> (2*event+cards[seat])) & 1
    first = next((j for j in range(3) if bet(j,0)),None)
    if first is None:
        return (0,0,0)
    nxt, last = (first+1)%3, (first+2)%3
    entered = [first]
    call = bet(nxt,1)
    if call:
        entered.append(nxt)
    if bet(last,2+call):
        entered.append(last)
    best = max(cards[j] for j in entered)
    winners = [j for j in entered if cards[j]==best]
    pot = 6+2*len(entered)
    assert pot%len(winners)==0
    result = tuple(-2-2*(j in entered)+(pot//len(winners))*(j in winners) for j in range(3))
    assert sum(result)==0
    return result

def moments(mix, seat):
    # Returns (unconditional IID payoff, sum of payoffs on LLL and HHH).
    iid, same = ZERO, ZERO
    for terms in product(*mix):
        masks = tuple(k for k,w in terms)
        weight = terms[0][1]*terms[1][1]*terms[2][1]
        results = [payoff(masks,c)[seat] for c in DEALS]
        iid += weight * F(sum(results),8)
        same += weight * (results[0]+results[-1])
    return iid, same

def finite(pair,N):
    # N/2 high and N/2 low, sampled without replacement.
    assert N>=4 and N%2==0
    iid, same = pair
    return (N*iid-same/2)/(N-1)

def check_solo_equilibrium():
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    v1 = -(1+17*a)/(8*(5+a))
    v2 = -(1-2*a)/4
    v3 = (79-89*a)/(40*(5+a))
    printed = 79*(1-a)/(40*(5+a))
    assert v1+v2+v3==ZERO
    assert printed-v3==a/(4*(5+a)) and (printed-v3).sign()>0
    for t in (ZERO,e):
        mix = profile(t)
        base = [moments(mix,j) for j in range(3)]
        assert [b[0] for b in base]==[v1,v2,v3]
        # Test every pure contingent plan, including nonstandard calls.
        # A mixed deviation is a convex combination of these payoffs.
        for j in range(3):
            count = 0
            for k in range(256):
                dev = mix.copy()
                dev[j] = [(k,ONE)]
                diff = moments(dev,j)[0]-base[j][0]
                assert diff.sign()<=0, (j,k,diff)
                count += int(diff==ZERO)
            print(f"t={float(t):.9f}, seat {j+1}: 256 plans, max gain 0, {count} tied best")
        # Alternate model: finite deck. Compare never bluffing in seat III.
        dev = mix.copy()
        dev[2] = [(plan(0,1),ONE)]
        new = moments(dev,2)
        assert new[0]==base[2][0]
        assert base[2][1]-new[1]==4*h*(1-e)
        for N in (4,6,10,52,100,10000):
            improvement = finite(new,N)-finite(base[2],N)
            assert improvement==2*h*(1-e)/(N-1) and improvement.sign()>0
    print("Independent deal payoffs:", *(f"{float(v):.12f}" for v in (v1,v2,v3)))
    print(f"Printed v3={float(printed):.12f}, sum error={float(printed-v3):.12f}")
    print(f"52-card alternative, player III gain {float(2*h*(1-e)/51):.12f} chips/hand")
    print("All assertions passed.")

def residual(pay, p):
    assert sum(p)==1 and min(p)>=0 and len(p)==len(pay)
    b = sum(u*w for u,w in zip(pay,p))
    g = [max(F(0),v-b) for v in pay]
    mass = sum(g)
    tv = sum(abs(gi-mass*w) for gi,w in zip(g,p))/(2*(1+mass))
    return max(g),tv

def extra_checks():
    # Nash's Example 3. Payoff advantage for the first action is 22*q-11.
    grid = [F(k,4) for k in range(5)]
    def regrets(x,y):
        gain = 22*y-11
        return max(0,gain)-x*gain
    equilibria = {(p,q) for p,q in product(grid, repeat=2)
                  if not regrets(p,q) and not regrets(q,p)}
    assert equilibria=={(0,0),(F(1,2),F(1,2)),(1,1)}
    assert regrets(1,0)==11
    # Label duplication. Probabilities are per label.
    for k in [2,5,10,100]:
        mid = k*k-1
        r,dist = residual([0]+[F(1,2)]*mid+[1],
                          [F(1,k)]+[F(1,k*(k+1))]*mid+[F(0)])
        merged = residual([0,F(1,2),1],[F(1,k),F(k-1,k),F(0)])
        assert (r,dist)==(F(k+1,2*k),F(k+1,k*(k+3)))
        assert merged==(r,F(k+1,3*k+2))
    # Sharp residual bound for m such that sqrt(m+7) is integral.
    for root in range(3,21):
        m = root*root-7
        t = F(1,2*(3+root))
        G = F(1,2)+(m-2)*t
        D = F(1,4)+(m-2)*t*t
        r,tv = residual([0]+[F(1,2)+t]*(m-2)+[1],
                        [D/G]+[t/G]*(m-2)+[(F(1,2)-D)/G])
        assert (r,tv)==(F(1,2),2*t)
    # Modular example. Exactly one completion of each partial observation.
    for n,q in [(3,2),(3,10),(4,3),(5,2)]:
        acts = list(product(range(q),repeat=n))
        law = [s for s in acts if sum(s)%q==0]
        for j in range(n):
            assert len({s[:j]+s[j+1:] for s in law})==len(law)==q**(n-1)
        for gap in [F(0),F(1,10),F(1)]:
            def u(s):
                return F(1) if sum(s)%q==0 else (1-gap if s[0]==0 else F(0))
            assert all(u((a,)+s[1:])<=1-gap for s in law for a in range(q) if a!=s[0])
            best = max(sum(u((a,)+s[1:]) for s in acts)/len(acts) for a in range(q))
            assert best-sum(map(u,acts))/len(acts)==(1-gap)*F(q-1,q)**2
    # Verify the formula for both players along the matching Lipschitz path.
    for L in [F(1,10),F(1,2),F(1),F(2),F(10)]:
        for i in range(-100,101):
            t = F(i,100)
            p = min(F(1),max(F(0),(1+L*t)/2))
            uA = 1+min(t,0)
            uB = 1-max(t,0)
            c = abs(t)/2
            payoffA = p*uA+(1-p)*c
            payoffB = p*c+(1-p)*uB
            avg = p*payoffA+(1-p)*payoffB
            x = abs(p-F(1,2))
            assert avg>=F(1,2)
            assert max(payoffA,payoffB)-avg==(F(1,2)-x)*(2*x+abs(t)*(F(1,2)-2*x))
    # Verify the rational perturbation family, using sqrt(25k^2-1)
    # is strictly between two consecutive integers.
    for k in range(1,1001):
        assert (5*k-1)**2<25*k*k-1<(5*k)**2
    print("Additional algebraic and finite example checks passed.")

if __name__=="__main__":
    check_solo_equilibrium()
    extra_checks()

