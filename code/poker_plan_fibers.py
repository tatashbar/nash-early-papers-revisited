"""Nash 1951 poker, full-plan equilibrium component. Uses poker_solo_equilibrium.py
from the same folder. Run with Python 3.9+ and standard library only. All decision
checks are exact. The written proof, including the all-boundary exclusion, is in
../proofs/poker_equilibrium_component.md.
"""
import sys
from pathlib import Path
from collections import defaultdict
from itertools import product
from math import prod
sys.path.insert(0, str(Path(__file__).resolve().parent))  # find the sibling module under python -I
from poker_solo_equilibrium import Q, ZERO, ONE, a, d, e, h, DEALS, plan, payoff, moments, profile


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def rank(rows):
    rows = [[Q(x) if isinstance(x, int) else x for x in row] for row in rows]
    r = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(r,len(rows)) if rows[i][j].sign()), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        rows[r] = [x/rows[r][j] for x in rows[r]]
        for i in range(r+1,len(rows)):
            if rows[i][j].sign():
                rows[i] = [x-rows[i][j]*y for x,y in zip(rows[i],rows[r])]
        r += 1
    return r


def normal(seat,k):
    # An opener never calls on that same hand. For II the immediate response
    # to I precedes II's opportunity to open, so event 1 must remain intact.
    events = ((1,2,3), (2,3), ())[seat]
    for r in (0,1):
        if k & (1 << r):
            for j in events:
                bit = 1 << (2*j+r)
                k = (k | bit) if r else (k & ~bit)
    return k


def classes():
    mix = profile(e/2)
    groups = []
    for seat in range(3):
        ref = moments(mix,seat)[0]
        by_plan = defaultdict(list)
        strict = []
        for k in range(256):
            alt = mix.copy()
            alt[seat] = [(k,ONE)]
            loss = ref-moments(alt,seat)[0]
            check(loss.sign()>=0,"profitable deviation")
            if loss.sign():
                strict.append(loss)
            else:
                by_plan[normal(seat,k)].append(k)
        check(all(len(by_plan[k]) for k,_ in mix[seat]),"missing support")
        print("Seat",seat+1,"best plans",sum(map(len,by_plan.values())),
              "strict losses",len(strict),"class sizes",
              [(k%4,len(by_plan[k])) for k in sorted(by_plan)])
        groups.append(by_plan)
    check([sorted(map(len,g.values())) for g in groups]==[[1,8],[1,4,4,16],[1,1]],
          "unexpected best response classes")
    return groups


def certify_equivalence(groups):
    # For fixed cards each other player can use only the four bits of its
    # actual rank. Repeat each of those bits on the unused rank.
    reps = [sum(3 << (2*j) for j in range(4) if w & (1 << j)) for w in range(16)]
    n = 0
    for i,g in enumerate(groups):
        for r,masks in g.items():
            for k in masks:
                if k==r:
                    continue
                for x,y,cards in product(reps,reps,DEALS):
                    p = [x,y]
                    p.insert(i,k)
                    original = payoff(p,cards)
                    p[i] = r
                    check(payoff(p,cards)==original,"inequivalent collapsed mask")
                    n += 1
    print("Payoff comparisons for unused-bit changes",n)


def fiber(groups):
    # Each column describes one plan's mass and active opening indicators.
    dims = []
    for g,rows in zip(groups,[(2,), (2,1), (1,)]):
        masks = sum(g.values(),[])
        mat = [[1]*len(masks)]+[[int(bool(k&b)) for k in masks] for b in rows]
        dims.append(len(masks)-rank(mat))
    check(dims==[7,22,0],"fiber rank")
    sizes = [{r%4:len(ks) for r,ks in g.items()} for g in groups]
    # Low bit=1, high bit=2. II's four masses in 00,10,01,11 order.
    check(all(x.sign()>0 for x in (a,1-a,e,d-e,1-d-e,h,1-h)),"strict margins")
    cuts = []
    for t in (ZERO,e):
        weights = (1-d-e+t,e-t,d-t,t)
        check(all(x.sign()>=0 for x in weights),"infeasible vertex")
        active = [j for j,w in enumerate(weights) if w.sign()]
        check(rank([[1]*len(active)]+[[int(bool(k&b)) for k in active]
                                      for b in (2,1)])==len(active),"vertex basis")
        cuts.append(prod(sizes[1][j] for j in active))
    nv = [prod(sizes[0].values()),sum(cuts),prod(sizes[2].values())]
    check(nv==[8,80,1],"vertex count")
    print("Fiber dimensions",dims,"sum",sum(dims))
    print("Seat II vertices by endpoint t=0,e",cuts)
    print("Vertex counts",nv,"product",prod(nv))


def gains(x,y,z,w):
    # Variables are the four opening probabilities alpha,delta,epsilon,eta.
    return (5-8*w+(2*w-1)*y+(6*w-7)*z, 5-8*w+(2*w-1)*x,
            -4+4*w+(6-2*w)*x, -8+(8-4*x)*y+8*x-4*x*z)


def reduced():
    # Check every pure corner, all seats, aggregating the 8 equally likely
    # deals. Independent mixing across own ranks extends by multiaffinity.
    def vals(v):
        x,y,z,w = v
        p = (plan(0,x),plan(z,y),plan(w,1))
        return tuple(map(sum,zip(*(payoff(p,cards) for cards in DEALS))))
    for v in product((0,1),repeat=4):
        for i,j in enumerate((0,1,1,2)):
            p,q = list(v),list(v)
            p[i],q[i] = 1,0
            check(vals(p)[j]-vals(q)[j]==gains(*v)[i],"gain polynomial")
    check(gains(a,d,e,h)==(ZERO,)*4,"interior indifference")
    base = [a,d,e,h]
    cols = []
    for i in range(4):
        v = base.copy()
        v[i] += ONE
        cols.append(gains(*v))  # exact derivative since multi-affine and zero at base
    check(rank(cols)==4,"singular behavior Jacobian")
    determinant = (2*h-1)*(-4*a)-(6*h-7)*(8-4*a)
    check(determinant==4*(5+a) and determinant.sign()>0,"2x2 determinant")
    check(5*a*a-21*a+6==ZERO and (10*a-21).sign()<0,"algebraic root")
    print("64 pure-corner gain tests passed. Behavior Jacobian rank 4.")
    print("Determinant in delta,epsilon of gains for alpha,eta is 4(5+alpha).")


if __name__=="__main__":
    g = classes()
    certify_equivalence(g)
    fiber(g)
    reduced()
    print("All exact checks passed. The all-boundary exclusion is a written proof.")

