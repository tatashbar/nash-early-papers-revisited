"""Recompute Table 5 of the note, the mixtures attaining the bound of Theorem 1 and
selected amounts quoted in the note. Python 3.10 or newer, standard library only.
"""
from decimal import Decimal, localcontext, ROUND_HALF_UP
from fractions import Fraction as F
from math import comb
from itertools import product


def accurate_balance(n,d):
    m=n//2
    v=sum(comb(2*j,j)*comb(2*m-2*j,m-j)*d**(2*j) for j in range(m+1))/4**m
    # Independent convolution as a separate check.
    law=[F(1)]
    for p in [(1+d)/2]*m+[(1-d)/2]*m:
        law=[(1-p)*x+p*y for x,y in zip(law+[0],[0]+law)]
    assert v==law[m]
    val=(Decimal(v.numerator)/Decimal(v.denominator)).quantize(Decimal('0.0001'), rounding=ROUND_HALF_UP)
    return str(val)


def residual():
    with localcontext() as ctx:
        ctx.prec=65
        cases=0
        branches=set()
        tol=Decimal('1e-55')
        for k,j in product([0,1,2,3,20,100,800,40000],range(1,101)):
            r=Decimal(j)/100
            z=Decimal(0)
            if k:
                stationary=r*r/(1+r+((1+r)**2+k*r*r).sqrt())
                boundary=(r*(1-r)/k).sqrt()
                z=min(stationary,boundary)
                branches.add('stationary' if z==stationary else 'capped')
            G=r+k*z
            D=r*r+k*z*z
            mass=[(r-D)/G,z/G,D/G]
            values=[Decimal(1),1-r+z,Decimal(0)]
            mult=[1,k,1]
            assert min(mass)>-tol
            assert abs(sum(a*b for a,b in zip(mult,mass))-1)<tol
            mean=sum(n*p*u for n,p,u in zip(mult,mass,values))
            assert abs(1-mean-r)<tol
            gains=[max(Decimal(0),v-mean) for v in values]
            total=sum(n*g for n,g in zip(mult,gains))
            step=sum(n*abs((p+g)/(1+total)-p) for n,p,g in zip(mult,mass,gains))/2
            assert abs(step-D/(1+G))<tol
            cases+=1
        assert len(branches)==2
        print("Residual attaining mixtures:",cases,"decimal checks (65 digits, tolerance 1e-55), both branches.")


def main():
    if not __debug__:
        raise SystemExit("Use unoptimized Python for these tests.")
    print("Table 5. Half-up rounding with rational arithmetic and independent convolution.")
    for n in (2,4,10,20,50):
        row=" & ".join([str(n)]+[accurate_balance(n,d) for d in (F(0),F(1,4),F(1,2),F(1))])
        print(row)
    rest()


def rest():
    residual()
    # The small update example has one best, 40000 intermediate and one worst option.
    n,p,v=40000,F(1,40400),F(202,1000)
    assert n*p+F(1,101)==1
    mean=n*p*v
    G=1-mean+n*(v-mean)
    assert mean==F(1,5) and (1-mean)/(1+G)==F(4,409) and (p+v-mean)/(1+G)==p
    assert F(-4*4**3+5*4**2+3*4+6,16*(3*4**3+2*4))==F(-49375,1000000)
    for x,want in [(F(3,16),F(5,44)),(F(13,16),F(-5,44))]:
        assert (32-64*x)/176==want
    assert F(19,20)*(-F(1,4))+F(1,20)*F(5,2)==F(-9,80)
    print("Step-size example, selected poker amounts and experimentation bound agree.")


if __name__=='__main__':
    main()
