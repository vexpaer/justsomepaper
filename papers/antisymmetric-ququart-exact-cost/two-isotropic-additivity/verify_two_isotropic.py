#!/usr/bin/env python3
"""Exact rational checks on isospectral rearrangements of rotated positive grids."""
from fractions import Fraction as F
from random import Random

r=Random(20261210)
cases=0
strict=0
for a,b in [(2,3),(3,3),(3,4),(4,5)]:
    n=a*b
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)
           if i//b!=j//b and i%b!=j%b]
    for _ in range(35):
        lam=[F(r.randrange(9)) for _ in range(n)]
        d=lam[:]
        free=set(range(n))
        r.shuffle(pairs)
        for i,j in pairs:
            if i not in free or j not in free: continue
            # A (3,4,5) orthogonal rotation of two eigenvectors yields
            # these diagonal coefficients; its only off-diagonals vanish
            # under both partial traces, since both coordinates differ.
            d[i]=(9*lam[i]+16*lam[j])/25
            d[j]=(16*lam[i]+9*lam[j])/25
            free-={i,j}
        for wi,wj in [(0,1),(1,0),(1,1),(1,7),(6,1)]:
            w,v=F(wi,a),F(wj,b)
            def sums(x):
                return ([sum(x[j::b]) for j in range(b)],
                        [sum(x[i*b:(i+1)*b]) for i in range(a)])
            def score(c,z):
                return w*sum(x*x for x in c)+v*sum(x*x for x in z)
            c,z=sums(d)
            h=[w*c[j]+v*z[i] for i in range(a) for j in range(b)]
            idx=sorted(range(n),key=lambda j:h[j])
            D=d[:]
            for j,s in zip(idx,sorted(lam)): D[j]=s
            assert sum(D[j]*h[j] for j in range(n))>=sum(d[j]*h[j] for j in range(n))
            q=score(*sums(D))
            assert q>=score(c,z)
            cases+=1
            strict+=q>score(c,z)
print(f"{cases} exact rational weighted rearrangements; {strict} strict improvements")
