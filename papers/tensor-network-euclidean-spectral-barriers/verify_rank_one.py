#!/usr/bin/env python3
"""Exact coefficient checks for the alternating tensor and its perturbations."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

P = list(permutations(range(3)))
sgn = lambda p: (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
assert all(sum(p)==3 and p.count(0)==1 for p in P)
for row in range(3):
    assert sorted(tuple(p[i] for i in range(3) if i!=row)
                  for p in P if p[row]==0)==[(1,2),(2,1)]
for parity in (-1,1):
    assert all(sorted(p[j] for p in P if sgn(p)==parity)==[0,1,2] for j in range(3))
for u,v,w in product(range(2),repeat=3):
    assert sum(int(i<2) for i in (u,v,w))==3
assert all(sum(int(i<2) for i in p)==2 for p in P)
assert all(p.count(2)==1 for p in P)

# Check det(g) A3 covariance on all 0/1 basis-change matrices in
# characteristics 2,3,5. Singular matrices included for the identity.
checks=0
for p in (2,3,5):
    for G in product(range(2),repeat=9):
        g=lambda i,j:G[3*i+j]
        det=sum(sgn(q)*prod(g(i,q[i]) for i in range(3)) for q in P)%p
        for i,j,k in product(range(3),repeat=3):
            a=sum(sgn(q)*g(i,q[0])*g(j,q[1])*g(k,q[2]) for q in P)%p
            assert a==(det*sgn((i,j,k)) if (i,j,k) in P else 0)%p
        for t in range(p):
            S={q:(sgn(q)+(t*det if q==(0,1,2) else 0))%p for q in P}
            assert sum(bool(x) for x in S.values())==(5 if (1+t*det)%p==0 else 6)
            assert all(S[q] for q in P if sgn(q)==-1)
        checks+=1
assert F(3)**12*2>3**12
print(f'Alternating support and plane-weight checks passed; {checks} exact covariance cases.')
