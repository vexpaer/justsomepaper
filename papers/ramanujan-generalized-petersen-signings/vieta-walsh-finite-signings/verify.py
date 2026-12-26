#!/usr/bin/env python3
"""Independent Vieta-Walsh finite certificates. Exact integer final tests."""
import numpy as np
import math,hashlib
from itertools import combinations
from fractions import Fraction

def C(n,k):return math.comb(n,k) if 0<=k<=n else 0
def mul(a,b,m,f):
    z=0
    for i in range(m):
        if (b>>i)&1:z^=a<<i
    for j in range(2*m-2,m-1,-1):
        if z>>j&1:z^=f<<(j-m)
    return z
def label(S,m,f):
    # expand by explicit summation of elementary symmetric monomials
    out=[]
    for j in range(1,len(S)+1):
        c=0
        for U in combinations(S,j):
            p=1
            for u in U:p=mul(p,u,m,f)
            c^=p
        out.append(c)
    return tuple(out)
def eigs(N,k,r):
    # action on incidence functions of j-subsets; j-th finite difference
    E=[]
    for j in range(k+1):
        E.append(sum((-1)**(j-s)*C(j,s)*C(k-s,r-s)*C(N-k-j+s,k-r-j+s) for s in range(j+1)))
    return E
def mat(N,k,r,m,anti):
    f={3:11,4:19,5:37}[m];subs=list(combinations(range(N),k));w=[label(s,m,f) for s in subs]
    assert len(set(w))==len(w)
    # independently test field inverse existence
    assert all(any(mul(a,b,m,f)==1 for b in range(1,1<<m)) for a in range(1,1<<m))
    n=len(w)
    A=np.zeros((n,n),dtype=np.int64)
    for i,j in combinations(range(n),2):
        if len(set(subs[i]).intersection(subs[j]))==r:
            B=w[j][::-1] if anti else w[j]
            A[i,j]=A[j,i]=(-1)**sum((x&y).bit_count()for x,y in zip(w[i],B))
    return A
def cert(M,q):
    # floating-point only proposes L; exact symmetric strict DD verifies residual
    n=len(M); eps=min(q/100,max(np.linalg.eigvalsh(M.astype(float))[0]/4,0))
    assert eps>0
    L=np.linalg.cholesky(M.astype(float)-eps*np.eye(n))
    for Q in (1000,10000,100000,1000000):
        R=np.rint(Q*L).astype(np.int64)
        bound=n*int(np.max(np.abs(R)))**2+Q*Q*int(np.max(np.abs(M)))
        assert bound < 2**62
        E=Q*Q*M-R@R.T
        assert n*int(np.max(np.abs(E))) < 2**62
        # strict DD + symmetry + positive diagonal entails PD
        assert np.array_equal(E,E.T)
        gap=int(np.min(2*np.diag(E)-np.sum(np.abs(E),axis=1)))
        if gap>0:return Fraction(gap,Q*Q)
    raise AssertionError("no certificate")
def bareiss(M):
    a=M.tolist();n=len(a);prev=1
    for k in range(n):
        pivot=a[k][k]
        assert pivot>0
        for i in range(k+1,n):
            for j in range(i,n):
                z=a[i][j]*pivot-a[i][k]*a[k][j]
                a[i][j],r=divmod(z,prev);assert r==0
                a[j][i]=a[i][j]
        prev=pivot
# Frozen selected variant and rational bound; no spectral optimizer executes.
specs=[]

v=[1,1,0,1,0,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,1]
bounds=[(281,100),(446,100),(599,100),(7,1),(893,100),(10,1),(11,1),(13,1),(14,1),(16,1),(17,1),(18,1),(20,1),(21,1)]
bounds +=[(math.isqrt(4*(C(N-2,2)-1)-1),1) for N in range(19,33)]
for N in range(5,33):
    m=3 if N<=8 else 4 if N<=16 else 5
    specs.append((N,2,0,m,v[N-5],*bounds[N-5]))
specs +=[(8,3,0,3,1,599,100),(7,3,1,3,1,8,1),(8,3,1,3,0,10,1),(9,3,1,4,1,13,1),(10,3,1,4,0,1573,100),(11,3,1,4,1,18,1)]
for N,k,r,m,anti,p,q in specs:
    A=mat(N,k,r,m,anti); n=len(A); d=C(k,r)*C(N-k,k-r)
    U=eigs(N,k,r)
    assert U[0]==d and all(abs(e)<d and e*e<=4*(d-1) for e in U[1:])
    assert np.all(np.sum(np.abs(A),axis=1)==d)
    assert p*p<4*(d-1)*q*q
    I=np.eye(n,dtype=np.int64)
    gaps=[cert(p*I+s*q*A,q) for s in (-1,1)]
    if n<=165:
        for s in (-1,1):bareiss(p*I+s*q*A)
    digest=hashlib.sha256((A+1).astype(np.uint8).tobytes()).hexdigest()[:16]
    print(f'N={N:2d} k={k} r={r} n={n:3d} variant={anti} rho<{p}/{q} unsigned={U} hash={digest} exactDD PASS bareiss={n<=165}',flush=True)
print(f'ALL {len(specs)} CASES PASS')
