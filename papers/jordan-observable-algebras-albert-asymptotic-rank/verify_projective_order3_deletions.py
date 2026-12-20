#!/usr/bin/env python3
"""Exact replay of centered Euclidean comparison on vertex subsets of PG(2,3).
No optimization solver or third-party dependencies are used."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json

def norm(v):
    v = tuple(x % 3 for x in v)
    return tuple(x * next(y for y in v if y) % 3 for x in v)

P = sorted({norm(v) for v in product(range(3), repeat=3) if any(v)})
V = range(26)

def shear(v, i, j, a):
    z = list(v)
    z[i] += a * z[j]
    return norm(z)

generators = [
    [P.index(shear(v, i, j, 1)) for v in P]
    + [13 + P.index(shear(v, j, i, -1)) for v in P]
    for i in range(3) for j in range(3) if i != j
]
generators += [list(range(13, 26)) + list(range(13))]

def floor2(i, j):
    i, j = sorted((i, j))
    if (i < 13) == (j < 13):
        return -1
    return 1 if sum(a*b for a, b in zip(P[i], P[j-13])) % 3 == 0 else -2

def orbits(m):
    unused = set(combinations(V, m))
    while unused:
        rep = min(unused)
        unused.remove(rep)
        queue = deque([rep])
        count = 1
        while queue:
            a = queue.popleft()
            for p in generators:
                b = tuple(sorted(p[i] for i in a))
                if b in unused:
                    unused.remove(b)
                    queue.append(b)
                    count += 1
        yield rep, count

def psd(mat, strict=False):
    A = [[F(v) for v in row] for row in mat]
    for i in range(len(A)):
        d = A[i][i]
        if d < 0 or (strict and d == 0):
            return False
        if d == 0:
            if any(A[i][j] for j in range(i+1, len(A))):
                return False
            continue
        for j in range(i+1, len(A)):
            for k in range(j, len(A)):
                A[j][k] -= A[i][j]*A[i][k]/d
    return True

def check_comparison(c):
    R = sorted(set(V)-set(c['deleted']))
    n, den = len(R), c['den']
    assert isinstance(den, int) and den > 0
    G = [[0]*n for _ in range(n)]
    for i in range(n):
        G[i][i] = den
    assert len(c['upper']) == n*(n-1)//2
    for (i,j), v in zip(combinations(range(n),2), c['upper']):
        assert isinstance(v,int) and 2*v >= den*floor2(R[i], R[j])
        G[i][j] = G[j][i] = v
    assert not any(map(sum,G)) and psd(G)

def check_obstruction(c):
    R = sorted(set(V)-set(c['deleted']))
    n = len(R)
    a = c['a']; assert len(a) == n and all(isinstance(v,int) for v in a)
    Q = [[2*a[i] if i==j else 0 for j in range(n)] for i in range(n)]
    f = 0
    for i,j,r,w in c['edges']:
        assert 0 <= i < j < n and r == floor2(R[i],R[j])
        assert isinstance(w,int) and w > 0
        Q[i][j] -= w; Q[j][i] -= w
        f += w*r
    assert f > 2*sum(a)
    # e_i-e_{n-1} basis of the vectors with zero sum.
    S = [[Q[i][j]-Q[i][-1]-Q[-1][j]+Q[-1][-1] for j in range(n-1)] for i in range(n-1)]
    assert psd(S,strict=True)

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):return (x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def div(x,y):r=y[0]**2-3*y[1]**2;return mul(x,(y[0]/r,-y[1]/r))
def sign(x):
 a,b=x
 if not a:return (b>0)-(b<0)
 if not b or (a>0)==(b>0):return 1 if a>0 else -1
 return (1 if a>0 else -1)*(1 if a*a>3*b*b else -1)
z=(F(0),F(0))

def check_quadratic(t):
    L=sorted(set(V)-set(t['deleted']));n=len(L)
    G=[[z if i!=j else (F(1),F(0)) for j in range(n)] for i in range(n)]
    for (i,j),v in zip(combinations(range(n),2),t['coeffs'],strict=True):
     val=tuple(map(F,v)); assert sign(sub(val,(F(floor2(L[i],L[j]),2),F(0))))>=0
     G[i][j]=G[j][i]=val
    from functools import reduce
    assert all(reduce(add,row,z)==z for row in G)
    rank=0
    for i in range(n):
     b=G[i][i];assert sign(b)>=0
     if b==z:
      assert all(G[i][j]==z for j in range(i+1,n));continue
     rank+=1
     for j in range(i+1,n):
      for k in range(j,n): G[j][k]=sub(G[j][k],div(mul(G[i][j],G[i][k]),b))
    assert rank==5

def check():
    for p in generators:
        assert sorted(p)==list(V)
        assert all(floor2(i,j)==floor2(p[i],p[j]) for i,j in combinations(V,2))
    J = json.loads(Path(__file__).with_name('projective_order3_deletion_certificates.json').read_text())
    for m in (4, 5, 6):
        reps = dict(orbits(m))
        uses = {}
        for lab,func in [('compare',check_comparison),('obstruct',check_obstruction),('alg',check_quadratic)]:
            uses[lab] = []
            for c in J[str(m)].get(lab,[]):
                d = tuple(c['deleted'])
                assert d in reps and not any(d in a for a in uses.values())
                func(c)
                uses[lab].append(d)
        missing=sorted(set(reps)-set(uses['compare'])-set(uses['obstruct'])-set(uses['alg']))
        assert not missing
        assert (len(reps),len(uses['obstruct']),sum(reps[d] for d in uses['obstruct'])) == {4:(15,9,11102),5:(28,7,17316),6:(72,6,11934)}[m]
        print(m, 'orbits',len(reps), 'subsets',sum(reps.values()),
            'compare',len(uses['compare'])+len(uses['alg']),sum(reps[d] for d in uses['compare']+uses['alg']),
            'obstruct',len(uses['obstruct']),sum(reps[d] for d in uses['obstruct']), 'missing',missing)
if __name__ == '__main__':
    check()
