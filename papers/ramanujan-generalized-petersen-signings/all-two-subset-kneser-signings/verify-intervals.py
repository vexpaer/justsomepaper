import numpy as np
from math import isqrt,comb
from itertools import combinations
import hashlib
import os
PURE_INTEGER = os.getenv("EXACT_MATMUL") == "integer"
def isprime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def matrix(N,p):
    b=np.full(p,-1,dtype=np.int8);b[0]=1
    for x in range(1,p):b[x*x%p]=1
    V=np.array(list(combinations(range(1,N+1),2)),dtype=np.int32)
    s=V.sum(axis=1)%p;t=V.prod(axis=1)%p;n=len(V)
    A=np.empty((n,n),dtype=np.int8)
    for i in range(0,n,128):
        z=V[i:i+128]
        dis=(z[:,0,None]!=V[:,0])&(z[:,0,None]!=V[:,1])&(z[:,1,None]!=V[:,0])&(z[:,1,None]!=V[:,1])
        A[i:i+128]=b[(s[i:i+128,None]+s)%p]*b[(t[i:i+128,None]+t)%p]*dis
    assert np.all(np.abs(A).sum(axis=1)==comb(N-2,2))
    return A
def cert(A,bound,sign,eps):
    n=len(A);M=A.astype(np.float64)
    M*=sign
    M.flat[::n+1]=bound-eps
    L=np.linalg.cholesky(M)
    del M
    for Q in (10000,30000,100000,200000):
        # integer matrix represented EXACTLY in binary64
        R=np.rint(Q*L);m=int(np.max(np.abs(R)))
        if n*m*m>=2**53:break
        assert m<2**53
        if PURE_INTEGER:R=R.astype(np.int64)
        # all floating multiplication and partial sum operations are exact integers; block residual checked in int64.
        # EXACT_MATMUL=integer uses pure int64 products instead (much slower), same bound ensures no overflow.
        low=None
        for i in range(0,n,128):
            G=(R[i:i+128]@R.T).astype(np.int64)
            E=(Q*Q)*sign*A[i:i+128].astype(np.int64)-G
            z=min(128,n-i);j=np.arange(z);E[j,i+j]+=Q*Q*bound
            assert n*int(np.max(np.abs(E)))<2**62
            margin=int(np.min(2*E[j,i+j]-np.sum(np.abs(E),axis=1)))
            low=margin if low is None else min(low,margin)
            if low<=0:break
        if low>0:return Q,low
    raise AssertionError('no cert')
for lo,N,p,eps in ((65,77,79,.25),(78,82,83,.25),(83,102,103,.25),(103,109,113,.25),(132,135,139,8.0),(140,144,151,8.0),(152,155,163,8.0)):
    assert isprime(p) and p>N
    bound=isqrt(4*(comb(lo-2,2)-1)-1)
    assert bound**2<4*(comb(lo-2,2)-1)
    print('begin',lo,N,p,bound,flush=True)
    A=matrix(N,p)
    assert np.array_equal(A,A.T) and np.all(np.diag(A)==0)
    print('hash',hashlib.sha256((A+1).astype(np.uint8).tobytes()).hexdigest()[:16],flush=True)
    print('PASS interval',lo,N,p,bound,cert(A,bound,-1,eps),cert(A,bound,1,eps),flush=True)
    del A
