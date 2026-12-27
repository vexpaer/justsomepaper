#!/usr/bin/env python3
"""Regression checks for affine equality and occupied-row saturation."""
from itertools import combinations,permutations,product
from math import prod
from random import Random
from fractions import Fraction
rng=Random(20261224)
N=8
f=tuple(range(7,-1,-1))
planes=[]
for s in combinations(range(N),4):
    if s[0]^s[1]^s[2]^s[3]==0:planes.append(s)
assert len(planes)==14
def plane_weight(g):
    return sum(prod(g[x]**2 for x in P) for P in planes)
def affine(g):
    # The sorted vector is distinct, so its value determines preimage.
    p=[f.index(i) for i in g]
    return all(p[x^y]==p[x]^p[y]^p[0] for x,y in product(range(N),repeat=2))
# On F2^3 every ordered 3-cube has rank 0,1,2,3. The rank 2 part gives
# precisely 168? compute directly rather than assuming its multiplicity.
count={0:{},1:{},2:{},3:{}}
for x,h,i,j in product(range(N),repeat=4):
    s=tuple(sorted({x,x^h,x^i,x^j,x^h^i,x^h^j,x^i^j,x^h^i^j}))
    k=len(s).bit_length()-1
    count[k][s]=count[k].get(s,0)+1
assert [len(count[k]) for k in range(4)]==[8,28,14,1]
assert all(len(set(count[k].values()))==1 for k in range(4))
print("exact support/multiplicities:",[(len(count[k]),next(iter(count[k].values()))) for k in range(4)])
maxv=plane_weight(f)
nmax=0;checked=0
for g in permutations(f):
    v=plane_weight(g)
    assert v<=maxv
    a=affine(g)
    assert (v==maxv)==a
    nmax+=a
    checked+=1
assert nmax==1344 and checked==40320
print("all 40320 distinct spectra permutations; affine equalities:",nmax)

# Test diagonal cube equality: exact Pauli expectation squared distribution and
# row saturation on all Gaussian-integer 2-qubit candidates with <=2 occupied
# positions. Actual stabilizer condition equivalence tested by commutators, not
# arbitrary guessed classification.
from math import isqrt
Z=(0,0)
IPOW=((1,0),(0,1),(-1,0),(0,-1))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def sq(a):return a[0]**2+a[1]**2
def exp(f,a,b):
    r=i=0
    for x,z in f.items():
        u=mul(conj(f.get(x^a,Z)),z)
        sign=-1 if (x&b).bit_count()%2 else 1
        r+=sign*u[0];i+=sign*u[1]
    u=mul((r,i),IPOW[(a&b).bit_count()%4])
    assert u[1]==0
    return u[0]
checked=sat=0
for n in (1,2):
    d=1<<n
    vals=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,1),(2,0),(1,2)]
    for k in (1,2):
        for supp in combinations(range(d),k):
            for co in product(vals,repeat=k):
                f=dict(zip(supp,co)); norm2=sum(sq(x) for x in co)
                E={(a,b):exp(f,a,b) for a,b in product(range(d),repeat=2)}
                assert sum(v*v for v in E.values())==d*norm2**2
                eq=sum(v**4 for v in E.values())==d*norm2**4
                suppP=[p for p,v in E.items() if v]
                if eq:
                    assert len(suppP)==d
                    assert all(abs(E[p])==norm2 for p in suppP)
                    assert all(((a&d2).bit_count()+(b&c).bit_count())%2==0
                               for (a,b),(c,d2) in product(suppP,repeat=2))
                    assert all((a^c,b^d2) in suppP for (a,b),(c,d2) in product(suppP,repeat=2))
                assert eq==all(abs(v) in (0,norm2) for v in E.values())
                sat+=eq;checked+=1
print("row saturation exact Pauli examples:",checked,"saturating:",sat)
print("PASS")

