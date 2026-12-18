from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd,lcm
import random
from sympy import Poly, cyclotomic_poly, symbols
x=symbols('x')
def residues(n,labels):
    L=n*lcm(*(abs(m) for _,_,m in labels))
    bypoint={}
    for col,(a,b,m) in enumerate(labels):
        u,v=(-(L//n)*a)%L, (-(L//n)*b)%L
        A=[i for i in range(L) if (m*i)%L==u]
        B=[j for j in range(L) if (m*j)%L==v]
        assert len(A)==len(B)==abs(m)
        for p in product(A,B):
            bypoint.setdefault(p,[0]*len(labels))[col]=Fraction(1,m)
    return list(bypoint.values())
def rank(rows):
    basis={}
    for rr in rows:
        r=list(map(Fraction,rr))
        for i in range(len(r)):
            a=r[i]
            if not a: continue
            if i not in basis:
                basis[i]=[e/a for e in r]
                break
            r=[e-a*f for e,f in zip(r,basis[i])]
    return len(basis)
def fourier(n,labels,bound):
    cycl=Poly(cyclotomic_poly(n,x), x)
    vec=[list(reversed(Poly(x**i,x).rem(cycl).all_coeffs())) for i in range(n)]
    f=defaultdict(dict)
    for i,(a,b,m) in enumerate(labels):
        for d,bb,mm,sign in [(a,b,m,1),(n-a,-b,-m,-1)]:
            for g in range(d,bound+1,n):
                for q in range(1,bound//g+1):
                    z=f[g*q,q*mm]
                    assert i not in z
                    z[i]=[int(p)*sign for p in vec[(bb*q)%n]]
    for rows in f.values():
        for j in range(cycl.degree()):
            yield [rows[i][j] if i in rows and j<len(rows[i]) else 0 for i in range(len(labels))]
case=[(1,0,1),(1,4,1),(3,0,-1),(3,4,-1),(2,0,2)]
r=residues(8,case)
assert rank(r)==4 and all(sum(t*c for t,c in zip(row,[1,1,-1,-1,-2]))==0 for row in r)
assert rank(fourier(8,case,60))==4
rng=random.Random(20261218)
cases=0; rows=0
for n in range(3,19):
    mixed=list(product(range(1,(n+1)//2),range(n),(-4,-3,-2,-1,1,2,3,4)))
    for _ in range(5):
        arr=rng.sample(mixed,18)
        R=residues(n,arr)
        assert rank(R)==rank(fourier(n,arr,6*n))
        cases+=1;rows+=len(R)
    for m in (1,2,3):
        fam=list(product(range(1,(n+1)//2),range(n),(-m,m)))
        R=residues(n,fam)
        assert all(sum(t!=0 for t in row)==1 for row in R)
        cases+=1;rows+=len(R)
print(f"{cases} exact mixed/pure grids; {rows} nonempty pole rows; degree-two kernel verified independently against Fourier coefficients")
