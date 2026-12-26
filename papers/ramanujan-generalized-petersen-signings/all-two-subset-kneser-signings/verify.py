#!/usr/bin/env python3
"""Exact rational Fourier bounds, exact integer PSD checks, and scope deduplication."""
from fractions import Fraction as F
from math import isqrt,comb
from itertools import combinations
import numpy as np
import hashlib
from functools import lru_cache

def isprime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
P=[p for p in range(3,205,2) if isprime(p)]
def chars(p):
    sq={x*x%p for x in range(1,p)}
    return [0]+[1 if t in sq else -1 for t in range(1,p)]
def ceil_sqrt(x):
    r=isqrt(x)
    return r+(r*r!=x)

# Machin identity with alternating-series rigorous interval; pi0 error < 1e-20.
def atan_bounds(x):
    s=sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(24)),F(0))
    return (s,s+x**49/49)
a,b=atan_bounds(F(1,5));c,d=atan_bounds(F(1,239))
pi0=F(314159265358979323846,10**20)
assert pi0-F(1,10**20)<16*a-4*d<16*b-4*c<pi0+F(1,10**20)
Q=10**10
# Taylor polynomial with 24 terms; |t|<4. Both remainders < 1e-20.
from math import factorial
assert F(4**48,factorial(48))<F(1,10**20)
assert F(4**49,factorial(49))<F(1,10**20)
def trig(j,p):
    j=j if 2*j<=p else j-p
    t=2*pi0*j/p;assert abs(t)<4
    C=sum(((-1)**i*t**(2*i)/factorial(2*i) for i in range(24)),F(0))
    S=sum(((-1)**i*t**(2*i+1)/factorial(2*i+1) for i in range(24)),F(0))
    # floor errors < 1/Q, pi perturbation < 1e-20, remainder < 1e-20.
    return ((C*Q).__floor__(),(S*Q).__floor__())

def dft_bound(g,T,p):
    C,S=zip(*T);R=0
    for f in range(p):
        a=sum(g[t]*C[f*t%p] for t in range(p))
        b=sum(g[t]*S[f*t%p] for t in range(p))
        # each coordinate error is less than 2p/Q
        R=max(R,ceil_sqrt((abs(a)+2*p)**2+(abs(b)+2*p)**2))
    return R

# Independently check the Gram identity and corrected scaling, including nonsquares and x=0.
grams=0;scales=0;freqchecks=0
covered={}
for p in P:
    c=chars(p)
    if p%4==3:
        H=np.array([[c[(i+j)%p]for j in range(p)]for i in range(p)],dtype=np.int64)
        R=np.array([[int((i+j)%p==0)for j in range(p)]for i in range(p)],dtype=np.int64)
        I=np.eye(p,dtype=np.int64);J=np.ones((p,p),dtype=np.int64)
        assert np.array_equal(H@R+R@H,0*I)
        for z in (-1,1):assert np.array_equal((H+z*R)@(H+z*R),(p+1)*I-J)
        grams+=1
    bounds={}
    T=[trig(j,p) for j in range(p)]
    for z2 in (-1,1):
        for z1 in (-1,1):
            a=c.copy();b=c.copy();a[0]=z1;b[0]=z2
            g=[a[(t+2)%p]*b[t] for t in range(p)]
            bounds[z1,z2]=dft_bound(g,T,p);freqchecks+=p
            for x in range(1,p):
                z1x=z1*c[x];aa=c.copy();aa[0]=z1x
                for t in range(p):
                    assert a[x*(t+2)%p]*b[x*x*t%p]==c[x]*aa[(t+2)%p]*b[t]
                    scales+=1
    if p%4==3:
        H=(p+1)*Q;H0=ceil_sqrt((p+1)*Q*Q)
    else:
        H=(p+1)*Q+2*ceil_sqrt(p*Q*Q);H0=Q+ceil_sqrt(p*Q*Q)
    U,z2=min((H+Q+2*max(H0,bounds[1,z],bounds[-1,z]),z)for z in (-1,1))
    ns=[N for N in range(33,min(p,180)+1) if U*U<2*(N-1)*(N-4)*Q*Q]
    if ns:
        print(f'p={p} z2={z2:+d} U={U}/{Q} N={ns[0]}..{ns[-1]}',flush=True)
    for N in ns:
        if N not in covered or U<covered[N][0]:covered[N]=(U,p,z2)

# Deduplicate actual previous dyadic and odd-prime theorems with exact radicals:
def rad_lt(N,p,a,k):
    # (a+k*sqrt(p))^2 < 2(N-1)(N-4)
    y=2*(N-1)*(N-4)-a*a-k*k*p
    return y>0 and y*y>4*a*a*k*k*p
old=set()
for N in range(33,181):
    q=1<<(N-1).bit_length()
    p=next(p for p in P if p>N);r=next(p for p in P if p>N and p%4==3)
    if rad_lt(N,q,q+1,2) or rad_lt(N,p,p+6,6) or rad_lt(N,r,r+6,4):old.add(N)
assert len(old)==41
new=set(covered)-old
assert sorted(covered)==[126,127,128,129,130,131,136,137,138,139,145,146,147,148,149,150,151,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180]
assert len(new)==22
print('exact Gram primes',grams,'corrected star scaled entries',scales,'rational Fourier coefficient bounds',freqchecks)
print('prior covered',len(old),sorted(old))
print('corrected analytic',len(covered),sorted(covered))
print('new analytic',len(new),sorted(new))
for N in sorted(new):
    U,p,z=covered[N]
    print('witness',N,p,z,U)

# independent construction of the 13 signed adjacency matrices: exact integer certificates
# R@R.T is accelerated via binary64 only when every term/sum is provably an EXACT integer
# in the IEEE-754 range (bound on the sum of absolute term values); otherwise integer matmul.
def exactgram(R):
    n=len(R);m=int(np.max(np.abs(R)))
    assert n*m*m<2**62
    if n*m*m<2**53:
        B=R.astype(np.float64)
        G=B@B.T
        assert np.all(G==np.rint(G))
        return G.astype(np.int64)
    return R@R.T
def cert(M):
    n=len(M);eps=min(.25,np.linalg.eigvalsh(M.astype(float))[0]/4);assert eps>0
    L=np.linalg.cholesky(M.astype(float)-eps*np.eye(n))
    for scale in (10000,100000,300000,1000000):
        R=np.rint(scale*L).astype(np.int64)
        B=n*int(np.max(np.abs(R)))**2+scale**2*int(np.max(np.abs(M)))
        assert B<2**62
        E=scale**2*M-exactgram(R)
        assert n*int(np.max(np.abs(E)))<2**62
        assert np.array_equal(E,E.T)
        gap=int(np.min(2*np.diag(E)-np.sum(np.abs(E),axis=1)))
        if gap>0:return scale,gap
    raise AssertionError("no positive-DD cert")
for N in range(33,60):
    p=next(p for p in P if p>N);b=chars(p);b[0]=1;b=np.array(b,dtype=np.int64)
    subs=np.array(list(combinations(range(1,N+1),2)));n=len(subs)
    s=subs.sum(axis=1)%p;t=subs.prod(axis=1)%p
    M=b[(s[:,None]+s)%p]*b[(t[:,None]+t)%p]
    H=np.zeros((n,n),dtype=np.int64)
    for x in range(1,N+1):
        has=np.any(subs==x,axis=1);H+=has[:,None]&has
    A=M*(H==0)
    assert np.array_equal(A,M+np.diag(np.diag(M))-M*H)
    d=comb(N-2,2);bound=isqrt(4*(d-1)-1);I=np.eye(n,dtype=np.int64)
    assert np.all(np.abs(A).sum(axis=1)==d) and (N-3)**2<=4*(d-1)
    assert bound**2<4*(d-1)
    certs=[cert(bound*I+sg*A)for sg in (-1,1)]
    print('finite',N,p,bound,hashlib.sha256((A+1).astype(np.uint8).tobytes()).hexdigest()[:16],certs,flush=True)
assert not old.intersection(range(33,60)) and not new.intersection(range(33,60))
print('TOTAL new distinct',len(new)+27,'remaining',148-len(old)-len(new)-27)
