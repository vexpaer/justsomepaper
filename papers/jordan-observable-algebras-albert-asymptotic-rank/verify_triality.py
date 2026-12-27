#!/usr/bin/env python3
"""Exact triality-weight supports, uniform marginals, scaling, and full thresholds."""
from itertools import product,permutations
from fractions import Fraction as F
from collections import Counter
from verify_five_grade import four_inputs

for n in range(3,64):
    a=(n+1)//3
    b=n-2*a
    for alt in (False,True):
        if (not alt and n<12) or (alt and n==4): continue
        u,v=(2*a,2*b) if alt else (a,b)
        assert 2*u!=v
        x,y=four_inputs(u,v,alt)
        d=n*(2*n-1) if alt else n*(n+1)//2
        assert 27*(x**3+2*y**3)>d**3,(n,alt)
counts=sum(n>=12 for n in range(3,64))+60

# Use doubled weights and fermionic subset labels.
V=[tuple(2*s*(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
S0,S1=([w for w in product((-1,1),repeat=4) if sum(x==1 for x in w)%2==p] for p in (0,1))
assert len(set(V+S0+S1))==24
Pc=((1,0),(0,1),(-1,-1))
def row(i,w,graded):
    return tuple(w)+(Pc[i] if graded else (0,0))
def D(i,graded):
    return (0,)*4+(tuple(-2*x for x in Pc[i]) if graded else (0,0))

def verify(graded):
    lists=[V,S0,S1]
    atoms=[]
    for v,a,b in product(*lists):
        if any(x+y+z for x,y,z in zip(v,a,b)):continue
        j=next(i for i,x in enumerate(v) if x)
        state={i for i in range(4) if b[i]>0}
        if v[j]>0:
            assert j not in state
            state.add(j)
        else:
            assert j in state
            state.remove(j)
        assert all((a[i]>0)==(i not in state) for i in range(4))
        atoms.append(tuple(row(i,w,graded) for i,w in enumerate((v,a,b))))
    assert len(atoms)==32
    probs=Counter()
    f=F(8,9) if graded else F(22,25)
    for a in atoms:
        for t in permutations(a):
            probs[t]+=f/(6*len(atoms))
    if graded:
        for t in permutations([D(i,1) for i in range(3)]):probs[t]+=F(1,54)
    else:
        for i,L in enumerate(lists):
            for w in L:
                for t in permutations((D(i,0),row(i,w,0),row(i,tuple(-x for x in w),0))):
                    probs[t]+=F(3,25)/(24*6)
    assert sum(probs.values())==1
    for t in probs:
        assert all(sum(c)==0 for c in zip(*t))
    for j in range(3):
        m=Counter()
        for t,p in probs.items():m[t[j]]+=p
        assert len(m)==(27 if graded else 25)
        assert min(m.values())==max(m.values())==F(1,len(m))
    return len(probs)
assert all(not any(x+y+z for x,y,z in zip(D(i,1),row(i,w,1),row(i,tuple(-z for z in w),1))) for i,L in enumerate((V,S0,S1)) for w in L)
print(counts,"exact full-dimension comparisons,",verify(True),verify(False),"supported uniform-marginal triples")

