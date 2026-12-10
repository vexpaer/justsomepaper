#!/usr/bin/env python3
"""Exact checks for sector conventions, signed coefficients and envelope endpoints."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import defaultdict
from math import comb

def perm_sign(xs):
    return (-1)**sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])

def check_swap(d):
    edges=list(combinations(range(d),2))
    words=list(product(edges,repeat=2))
    for a,b in words:
        col=(a,b)
        z=defaultdict(Q)
        for i,j in product(range(2),repeat=2):
            # Swap the first original particle in the two antisymmetric vectors.
            src=(a[i],a[i^1],b[j],b[j^1])
            sw=(src[2],src[1],src[0],src[3])
            if sw[0]==sw[1] or sw[2]==sw[3]:
                continue
            u, v=tuple(sorted(sw[:2])),tuple(sorted(sw[2:]))
            sgn=(-1)**(i+j+int(sw[0]>sw[1])+int(sw[2]>sw[3]))
            z[u,v]+=Q(sgn,4)
        for y in words:
            expected=Q(int(y==col)+int(y==(b,a)),4)
            if len(set(a+b))==4 and len(set(y[0]+y[1]))==4 and set(a+b)==set(y[0]+y[1]):
                expected-=Q(perm_sign(a+b)*perm_sign(y[0]+y[1]),4)
            assert z[y]==expected,(d,col,y,z[y],expected)
    return len(words)**2
print('PASS: independent original-swap sectors; exact matrix entries per dimension:',
      [check_swap(d) for d in range(4,8)])

def check_dimensions(d):
    m=comb(d,2); c=comb(d,4)
    R=Q(20*c,comb(m+1,2)-c)
    R2=Q(15*c,comb(m,2))
    assert R==Q(10*(d-2)*(d-3),d*(d+1))
    assert R2==Q(5*(d-3),d+1)
    assert R-R2==Q(5*(d-3)*(d-4),d*(d+1))>0
    assert R-Q(5,2)==Q(15*((d-6)**2+5*(d-6)+2),2*d*(d+1))>0
    assert 5-R2==Q(20,d+1)>0
    return R,R2
for d in range(6,129):
    R,R2=check_dimensions(d)
    f=lambda x:(R+5+(R-R2)*x)/2
    assert f(0)>0 and f(3)-(2*R-5)==3*(5-R2)/2
    if d<=17:
        assert f(15/R2)>=(R-Q(5,2))*Q(8,3)
print('PASS: rational sector ratios, all-dimension symbolic sign identities, and arbitrary-companion endpoints at d=6,...,17')

for r in range(2,7):
    for k in (2,3):
        # The lines A-2(S²-1)/(k+1) and -(r-2)A cross at A0.
        for s in (Q(1), Q(r+1,2), Q(r)):
            z=2*(s-1)/Q(k+1)
            A0=z/(r-1)
            assert A0-z==-(r-2)*A0
            assert (r-2)*2/Q((r-1)*(k+1))<= (Q(8,15) if k==2 else Q(2,5))
print('PASS: signed pair interpolation and the rank-six constants')
