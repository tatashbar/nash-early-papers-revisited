"""Exact support classification and deviation tests. No numerical solver.
Write q for the common probability of +1 among the auxiliary players.
The main case uses Q[q]/(q^2 - 1/2). Choose the positive root q.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import prod, comb
import io, csv

ROOT=Path(__file__).resolve().parent
def differences(s, boundary=False):
    # s[0] is X's sign. s[1:] are the signs around the auxiliary ring.
    x,*y=s
    factors=[F((1+a)*(1+b),2)-1 for a,b in zip(y[::2],y[1::2])]
    main=-prod(factors)
    if boundary:
        main=(main-F(1,4))/2
    chain=[F(2*v-x,4) for v in y[1:]] + [F(x-2*y[0],4)]
    return [main]+chain

def make_table(boundary):
    n=5 if boundary else 7
    table={}
    for s in product((-1,1),repeat=n):
        d=differences(s,boundary)
        table[s]=tuple((1+v*g)/2 for v,g in zip(s,d))
        assert all(0<=z<=1 for z in table[s])
    for s in table:
        for i in range(n):
            a=s[:i]+(1,)+s[i+1:]
            b=s[:i]+(-1,)+s[i+1:]
            assert table[a][i]-table[b][i]==differences(s,boundary)[i]!=0
    name="five.csv" if boundary else "seven.csv"
    stream=io.StringIO(newline="")
    w=csv.writer(stream)
    players=["X"]+[f"Y{j}" for j in range(1,n)]
    w.writerow(["sign_"+i for i in players]+["payoff_"+i for i in players])
    for s in table:
        w.writerow(s+table[s])
    raw=stream.getvalue().encode("utf-8")
    path=ROOT/name
    if path.exists():
        assert raw==path.read_bytes()
    else:
        path.write_bytes(raw)
    print(f"{name}: {len(table)} pure profiles, no unilateral pure ties.")
    return table

# Ordinary univariate polynomials with low degree first.
def pmul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            out[i+j]+=u*v
    return out

def ppow(a,n):
    out=[F(1)]
    for _ in range(n):
        out=pmul(out,a)
    return out

def primary_polynomial(table,boundary):
    # Derive the payoff difference directly from all pure rows.
    k=(4 if boundary else 6)
    out=[F(0)]*(k+1)
    for y in product((-1,1),repeat=k):
        delta=table[(1,)+y][0]-table[(-1,)+y][0]
        pos=y.count(1)
        for j in range(k-pos+1):
            out[pos+j]+=delta*(-1)**j*comb(k-pos,j)
    target=ppow((-1,0,2),k//2)
    if boundary:
        target[0]+=F(1,4)
        target=[a/2 for a in target]
    assert out==[-a for a in target]
    print("  X difference coefficients from constant upward:",", ".join(map(str,out)))
    return out

def support_cases(k):
    # Each Y has five possible sign descriptions (pure -, interior below
    # the threshold, interior at it, interior above, pure +).
    # First entry records the pure action or zero for a mixture. Second
    # entry is the sign of its mean minus X's half-mean threshold.
    options=((-1,-1),(0,-1),(0,0),(0,1),(1,1))
    survives=set()
    supports=set()
    count=0
    for state in product(options,repeat=k):
        acts=tuple(t[0] for t in state)
        signs=tuple(t[1] for t in state)
        incentives=signs[1:]+(-signs[0],)
        supports.add(acts)
        count+=1
        if all(d==0 or d==a for a,d in zip(acts,incentives)):
            survives.add(state)
    assert len(supports)==3**k
    assert survives=={((0,0),)*k}
    print(f"  {count} auxiliary sign patterns, covering {3**k} auxiliary supports.")
    print(f"  Including X: {3**(k+1)} support types, only the all-threshold auxiliary case survives.")
    # Remaining choices for X: pure -, interior, pure +.
    if k==6:
        assert (2*F(1,4)**2-1)<0 and (2*F(3,4)**2-1)>0
        # q^2=1/2 has only one root in [1/4,3/4].
        assert F(1,4)**2 < F(1,2) < F(3,4)**2
    else:
        # -(f^2+1/4)/2 is strictly negative. X must choose -.
        assert k==4

def mul(z,w):
    a,b=z
    c,d=w
    return a*c+b*d/2,a*d+b*c

def check_returns(table,probs):
    n=len(probs)
    for i in range(n):
        values=[]
        for move in (-1,1):
            a=b=F(0)
            mass=[F(0),F(0)]
            for s,payoffs in table.items():
                if s[i]!=move:
                    continue
                weight=(F(1),F(0))
                for j,sign in enumerate(s):
                    if i==j:
                        continue
                    h,l=probs[j]
                    weight=mul(weight,(h,l) if sign==1 else (1-h,-l))
                mass[0]+=weight[0]
                mass[1]+=weight[1]
                a+=payoffs[i]*weight[0]
                b+=payoffs[i]*weight[1]
            assert mass==[1,0]
            assert b==0
            values.append(a)
        if n==5 and i==0:
            assert values[0]>values[1] and probs[i]==(0,0)
            print("  X payoff for - and +:",*values)
        else:
            assert values==[F(1,2),F(1,2)]
    print(f"  All {n*2} pure returns checked against independent opponents.")

def rank_exact(A):
    A=[list(map(F,row)) for row in A]
    r=0
    for j in range(len(A[0])):
        q=next((p for p in range(r,len(A)) if A[p][j]),None)
        if q is None:
            continue
        A[r],A[q]=A[q],A[r]
        A[r]=[v/A[r][j] for v in A[r]]
        for p in range(r+1,len(A)):
            A[p]=[b-A[p][j]*a for a,b in zip(A[r],A[p])]
        r+=1
    return r

def jacobian():
    # X row vanishes as all three factors are zero.
    J=[[0]*7]
    for i in range(1,7):
        row=[0]*7
        row[0]=-1 if i<6 else 1
        row[i+1 if i<6 else 1]=2 if i<6 else -2
        J.append([F(a,4) for a in row])
    assert rank_exact(J)==6
    assert all(sum(a*b for a,b in zip(row,[2]+[1]*6))==0 for row in J)
    print("  Indifference Jacobian rank 6/7. Null vector (2,1,1,1,1,1,1).")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Re-enable assertions.")
    for boundary in (False,True):
        table=make_table(boundary)
        primary_polynomial(table,boundary)
        support_cases(4 if boundary else 6)
        if boundary:
            probs=[(F(0),F(0))]+[(F(1,4),F(0))]*4
        else:
            probs=[(F(-1,2),F(2))]+[(F(0),F(1))]*6
            jacobian()
        check_returns(table,probs)
    print("Both exact games verified.")

