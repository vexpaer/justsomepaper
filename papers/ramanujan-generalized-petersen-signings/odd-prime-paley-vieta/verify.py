#!/usr/bin/env python3
"""Exact integer audits and certificate checks for Paley--Vieta signings."""
from math import isqrt
from fractions import Fraction as F
from itertools import combinations
import numpy as np
import hashlib

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

P=[p for p in range(3,1400,2) if prime(p)]
def nxt(N,mod=None):
    return next(p for p in P if p>N and (mod is None or p%4==mod))

def strict(N,p,k,c=6):
    # (p+c+k sqrt(p))^2 < 2(N-1)(N-4), avoiding a square root.
    p=F(p);a=p+c;Y=2*(N-1)*(N-4)-a*a-k*k*p
    return Y>0 and Y*Y>4*a*a*k*k*p

assert strict(1029,F(6*1029,5),6)
# derivative of root target > sqrt(2)>7/5;
# derivative of 6N/5+6 sqrt(6N/5)+6 is <=6/5+18/(5 sqrt(6*1029/5)) < 7/5.
assert F(6*1029,5)>18**2 and F(7,5)**2<2
a=[N for N in range(318,1029) if strict(N,nxt(N),6)]
assert len(a)==711
rows=[]
for N in range(33,1029):
    pp=nxt(N);pq=nxt(N,3)
    if strict(N,pq,4): rows.append((N,pq,4))
    elif strict(N,pp,6):rows.append((N,pp,6))
assert [N for N,p,k in rows if N>=181]==list(range(181,1029))
assert len([N for N,p,k in rows if N>=181])==848
extra=[N for N,p,k in rows if N<181]
print('original actual-prime bound 711/711; exact Nagura endpoint and derivative inequalities PASS')
print('improved all-N band 181..1028 848/848; additional lower N:',extra)
print('N=181 witness',next((p,k)for N,p,k in rows if N==181))
print('N=180 both analytic odd-prime bounds fail:',nxt(180),nxt(180,3))
# Difference-set and star-kernel audits: explicit squares, not Euler criterion.
def tables(p):
    S={x*x%p for x in range(1,p)}
    a=[0]+[1 if x in S else -1 for x in range(1,p)];b=a.copy();b[0]=1
    return a,b
grams=0;stars=0;hyper=0
for p in [x for x in P if 7<=x<=500]:
    a,b=tables(p)
    if p<=29:
        Q=np.array([[a[(u+v)%p]for v in range(p)]for u in range(p)],dtype=np.int64)
        I=np.eye(p,dtype=np.int64);J=np.ones((p,p),dtype=np.int64)
        H=np.array([[b[(u+v)%p]for v in range(p)]for u in range(p)],dtype=np.int64)
        assert np.array_equal(Q@Q.T,p*I-J)
        if p%4==3:assert np.array_equal(H@H.T,(p+1)*I-J)
        grams+=1
    for x in range(1,p):
        # exact agreement outside the two roots; exact total two root discrepancies
        err=0
        for t in range(p):
            h=b[(t+2*x)%p]*b[x*t%p]
            v=a[x]*a[t*(t+2*x)%p]
            delta=abs(h-v)
            assert delta==(1 if t in (0,(-2*x)%p) else 0)
            err+=delta;stars+=1
        assert err==2
    # distribution of s=(u+1/u)/2, u nonzero, is 1+chi(s^2-1).
    counts=[0]*p
    for u in range(1,p):counts[((u+pow(u,-1,p))*pow(2,-1,p))%p]+=1
    for s in range(p):
        assert counts[s]==1+a[(s*s-1)%p];hyper+=1
    assert sum(a[(s*s-1)%p]for s in range(p))==-1
print('integer Gram tables',grams,'star root identities',stars,'hyperbola counts',hyper,'PASS')

def cert(M,q):
    n=len(M);eps=min(q/100,max(np.linalg.eigvalsh(M.astype(float))[0]/4,0))
    assert eps>0
    L=np.linalg.cholesky(M.astype(float)-eps*np.eye(n))
    for Q in (1000,10000,100000,1000000):
        R=np.rint(Q*L).astype(np.int64)
        bound=n*int(np.max(np.abs(R)))**2+Q*Q*int(np.max(np.abs(M)))
        assert bound<2**62
        E=Q*Q*M-R@R.T
        assert n*int(np.max(np.abs(E)))<2**62
        assert np.array_equal(E,E.T)
        gap=int(np.min(2*np.diag(E)-np.sum(np.abs(E),axis=1)))
        if gap>0:return F(gap,Q*Q)
    raise AssertionError("no certificate")
specs=[(6,7,446,100),(9,11,893,100),(10,11,10,1),(11,13,11,1),(12,13,13,1),(16,17,18,1),(17,19,20,1),(18,19,21,1),(19,23,23,1),(20,23,24,1),(21,23,26,1),(22,23,27,1),(28,29,3599,100)]
for N,p,bound,q in specs:
    a,b=tables(p);b=np.array(b,dtype=np.int64)
    subs=list(combinations(range(1,N+1),2));n=len(subs)
    ix=np.array(subs);s=ix.sum(axis=1)%p;t=ix.prod(axis=1)%p
    M=b[(s[:,None]+s)%p]*b[(t[:,None]+t)%p]
    H=np.zeros((n,n),dtype=np.int64)
    for x in range(1,N+1):
        has=np.any(ix==x,axis=1);H+=has[:,None]&has
    A=M*(H==0)
    assert np.array_equal(A,M+np.diag(np.diag(M))-H*M)
    d=(N-2)*(N-3)//2
    assert np.all(np.abs(A).sum(axis=1)==d)
    assert (N-3)**2<=4*(d-1) and N-3<d
    assert bound*bound<4*(d-1)*q*q
    I=np.eye(n,dtype=np.int64)
    for sg in (-1,1):assert cert(bound*I+sg*q*A,q)>0
    print(f'N={N} p={p} rational-bound={bound}/{q}, signed hash={hashlib.sha256((A+1).astype(np.uint8).tobytes()).hexdigest()[:16]}, exact-PD PASS')
print('finite signings 13/13 exact integer-certified')
