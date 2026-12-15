"""Exact tests for the all-spreads and variance bounds. Standard library."""
from math import comb
from itertools import combinations_with_replacement as multisets

def check(c):
    if not c:
        raise ArithmeticError('failed inequality or equality classification')

def mass(w,L):
    f=[1]
    for t in w:
        f=[a*(L-t)+b*t for a,b in zip(f+[0],[0]+f)]
    return f[len(w)//2]  # denominator L**n

def test(n,L):
    m=n//2
    den=(n*L)**2
    C=[comb(2*j,j)*comb(n-2*j,m-j)*den**(m-j) for j in range(m+1)]
    Wscale=4**m*n**n
    memo={}
    def B(v):
        if v not in memo:
            memo[v]=sum(c*v**j for j,c in enumerate(C))
        return memo[v] # represents B(sqrt(v/den)) times (4*den)**m
    hits=0
    eq=0
    for w in multisets(range(L+1),n):
        hits+=1
        x=[2*t-L for t in w]
        mu2=sum(x)**2
        M=n*sum(t*t for t in x)
        V=M-mu2
        d2=(n*(w[-1]-w[0]))**2
        W=mass(w,L)*Wscale
        check(0<=V<=d2<=den)
        check(W<=B(V)<=B(d2))
        split=all(t==w[0] for t in w[:m]) and all(t==w[-1] for t in w[m:]) and w[0]+w[-1]==L
        check((W==B(V))==split and (W==B(d2))==split)
        S2=(den+M)**2-4*mu2*den
        check(S2==(den-M)**2+4*V*den)
        check(W**2*(den+V)**(2*m)<=S2**m*B(V)**2)
        check((B(d2)-W)*(2*m-1)*den>=m*B(0)*(d2-V))
        eq+=int(split)
    print(f'n={n}, denominator={L}, sorted profiles={hits}, attaining own-spread bound={eq}')
    return hits

if __name__=='__main__':
    print('Total profiles',sum(test(n,L) for n,L in [(2,50),(4,24),(6,16),(8,10),(10,9),(12,6),(14,5),(20,4)]))
    print('All four inequalities and equality checks passed.')

