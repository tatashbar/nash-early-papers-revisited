"""Independent finite checks. Use Python >=3.9 with assertions enabled.
Integer arithmetic, no third-party packages or files needed.
"""
from itertools import product
from fractions import Fraction as F

Q = 4
def compositions(k, total=Q):
    if k == 1:
        yield (total,)
    else:
        for b in range(total+1):
            for rem in compositions(k-1, total-b):
                yield (b,)+rem

def check(x,v,scale):
    """x is a probability vector divided by Q. Pure values are v/scale."""
    assert sum(x)==Q and min(x)>=0 and scale>0 and len(x)==len(v)
    B=sum(p*t for p,t in zip(x,v))        # mean B / (Q*scale)
    M=max(v)
    assert B<=Q*M
    equilibrium=(B==Q*M)
    assert equilibrium == all(not p or t==M for p,t in zip(x,v))
    gain=tuple(max(0,Q*t-B) for t in v)  # positive gains in units of 1/(Q*scale)
    Z=Q*scale+sum(gain)
    y=tuple(p*scale+g for p,g in zip(x,gain))  # updated probabilities y/Z
    assert Z>0 and sum(y)==Z and min(y)>=0
    assert equilibrium == all(Q*b==p*Z for p,b in zip(x,y))
    assert equilibrium == (sum(gain)==0)
    assert sum((Q*b-p*Z)*t for p,b,t in zip(x,y,v)) == sum(g*g for g in gain)
    worst=min((i for i,p in enumerate(x) if p),key=lambda i:v[i])
    assert gain[worst]==0
    assert equilibrium or Q*y[worst]<x[worst]*Z
    return equilibrium

def tabulate():
    """All 2x2 tables, entries -1,0,1. 'Row' and 'column' are independent."""
    grid=tuple(compositions(2))
    tables=list(product((-1,0,1),repeat=4))
    data={}
    for table in tables:
        for x in grid:
            for y in grid:
                v=(table[0]*y[0]+table[1]*y[1],table[2]*y[0]+table[3]*y[1])
                eq=check(x,v,Q)
                # A candidate counters the original profile if every supported
                # action is maximal against the ORIGINAL opponent.
                best=tuple(q for q in grid if sum(q[i]*v[i] for i in range(2))==Q*max(v))
                assert best
                assert eq==(x in best)
                assert all((q in best) == all(q[i]*(v[j]-v[i])<=0
                            for i,j in product(range(2),repeat=2)) for q in grid)
                data[table,x,y]=best
    total=profiles=counters=on_grid=0
    for row,col in product(tables,repeat=2):
        total+=1
        column=(col[0],col[2],col[1],col[3])
        for x,y in product(grid,repeat=2):
            profiles+=1
            bx=data[row,x,y]
            by=data[column,y,x]
            counters+=len(bx)*len(by)
            on_grid+=int(x in bx and y in by)
    assert total==6561 and profiles==164025
    print(f"{total:,} complete two-player games, {profiles:,} game/profile pairs.")
    print(f"{counters:,} countering profile pairs on the grid, {on_grid:,} self-countering.")
    print("Grid covers quarter probabilities only. Existence is not inferred from the grid.")

def local():
    count=0
    for k in range(1,6):
        for x in compositions(k):
            for v in product(range(-2,3),repeat=k):
                check(x,v,1)
                count+=1
    print(f"{count:,} local tests with one through five actions and five payoff levels.")

def original_limit(v,lam=None):
    m=max(v)
    w=tuple(int(t==m) if lam is None else max(0,1+lam*(t-m)) for t in v)
    return tuple(F(a,sum(w)) for a in w)

def dissertation():
    # Dominance game, rows T,B and columns L,R. Row and column values below
    # use the opponent's probability of L or T, respectively.
    for i in range(101):
        q=F(i,100)
        v=(2+q,1)
        for lam in (None,1,2,10,100):
            assert original_limit(v,lam)==(1,0)
    print("Dominance example: both limit responses are constant, all tested weights agree.")
    # Zero-sum game with row matrix diag(2,1). The limiting rule returns
    # only pure or half-half strategies, so these nine pairs exhaust its image.
    options=(F(0),F(1,2),F(1))
    for p,q in product(options,repeat=2):
        r=original_limit((2*q,1-q))[0]
        c=original_limit((-2*p,-(1-p)))[0]
        assert (r,c)!=(p,q)
    p=q=F(1,3)
    assert 2*q==1-q and -2*p==-(1-p)
    print("Zero-sum example: all 9 possible limit outputs fail to be fixed.")
    print("Exact equilibrium at (1/3,1/3) survives. The limit map sends it to (1/2,1/2).")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Run without -O.")
    tabulate()
    local()
    dissertation()
    print("All exact checks passed.")
