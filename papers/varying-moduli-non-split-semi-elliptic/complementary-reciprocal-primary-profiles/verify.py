#!/usr/bin/env python3
"""Exact block-product, primary Smith-profile, and actual Tate-grid replay checks."""
from itertools import product
from collections import Counter
from fractions import Fraction
from math import prod
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

def projective(l,d):
    return [(0,)*j+(1,)+w for j in range(d) for w in product(range(l),repeat=d-j-1)]

def coeff(l,d):
    a=[1]
    for _ in range(d):
        b=[0]*(len(a)+l-1)
        for i,x in enumerate(a):
            for j in range(l):b[i+j]+=x
        a=b
    return a

def profile(l,d,t):
    k=(l**d-l)//(l-1);m=t//2;shift=m*(d-2)
    a=Counter({1:(t-1)*k})
    if t%2:
        c=coeff(l,d)
        for s in range(1,d):a[l**(shift+d-1-s)]+=c[(l-1)*s]
    else:a[l**shift]+=k
    return +a

def design(l,d):
    points=projective(l,d);planes=points
    A=Matrix([[int(sum(x*y for x,y in zip(p,h))%l==0) for p in points] for h in planes])
    v=A.rows;k=v-1; B=Matrix(k,k,lambda i,j:A[i,j]-A[i,k]);C=Matrix(k,k,lambda i,j:A[j,i]-A[k,i])
    mu=l**(d-2)
    assert A==A.T and B==C and B*B==mu*Matrix.eye(k)
    assert set(B).union(C)<={-1,0,1}
    return B,C

def local_smith(A,p,K):
    mod=p**K;A=[[int(x)%mod for x in r] for r in A.tolist()];out=Counter();e=0
    while A:
        n=len(A)
        pos=next(((i,j) for i in range(n) for j in range(n) if A[i][j]%p),None)
        if pos is None:
            assert mod>p and all(x%p==0 for r in A for x in r)
            A=[[x//p for x in r] for r in A];mod//=p;e+=1;continue
        i,j=pos;A[0],A[i]=A[i],A[0]
        for r in A:r[0],r[j]=r[j],r[0]
        inv=pow(A[0][0],-1,mod);base=A[0]
        A=[[(r[k]-r[0]*inv*base[k])%mod for k in range(1,n)] for r in A[1:]]
        out[p**e]+=1
    return out

def loc(id,p):
    P=p*p;D,u=divmod(id,P);return (D%p+p*(u%p),D//p+p*(u//p))
def crt(x,y,P,Q):return (x+P*((y-x)*pow(P,-1,Q)%Q))%(P*Q)

def valuation(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return p**e

def local_profile(C,p):
    R=Counter()
    for n,c in C.items():R[valuation(n,p)]+=c
    return R

def expected_snf(C,primes):
    lists=[]
    for p in primes:
        a=local_profile(C,p);lists.append([x for x,c in sorted(a.items()) for _ in range(c)])
    return Counter(prod(a) for a in zip(*lists))

def eliminate_sparse(rows,localvars,xvars,row):
    # Actual row operations via column incidence. All pivots must be literal units.
    cols={}
    for i,r in enumerate(rows):
        for k in r:cols.setdefault(k,set()).add(i)
    alive=set(range(len(rows)));pivots=0
    for k in localvars:
        j=next(i for i in cols[k] if abs(rows[i][k])==1)
        r=rows[j];c=r[k]
        for i in list(cols[k]-{j}):
            target=rows[i];m=target[k]*c
            for v,a in r.items():
                old=target.get(v,0);new=old-m*a
                if new:
                    target[v]=new
                    if not old:cols.setdefault(v,set()).add(i)
                else:
                    if old:cols[v].remove(i)
                    target.pop(v,None)
        for v in r:cols[v].remove(j)
        alive.remove(j);pivots+=1
    assert len(alive)==1
    r=rows[alive.pop()];got=[r.get(v,0) for v in xvars]
    assert got==row or got==[-a for a in row]
    assert set(r)<=set(xvars)
    return pivots


import numpy as np
from sympy import kronecker_product
from random import Random

def snf_counts(B):
    S=smith_normal_form(B,domain=ZZ)
    return Counter(abs(int(S[i,i])) for i in range(S.rows))

def block_product(ell,dims):
    t=len(dims);bs=[design(ell,d)[0] for d in dims]
    ks=[B.rows for B in bs];N=prod(ks);b=t+1
    # Actual full integer block multiplication, using independent axis arrays.
    # Every partial product is signed; dot length <= b*N, so no int64 overflow.
    assert b*N < 2**32
    factors=[]
    eye=np.eye(N,dtype=np.int64)
    for j in range(t):
        X=np.array([[1]],dtype=np.int64)
        for i,B in enumerate(bs):
            Z=np.array(B.tolist(),dtype=np.int64) if i==j else np.eye(ks[i],dtype=np.int64)
            X=np.kron(X,Z)
        factors.append(X)
    M=np.eye(b*N,dtype=np.int64)
    for j,X in enumerate(factors):
        K=np.kron(np.eye(b,dtype=np.int64),X)
        K[j*N:(j+1)*N,(j+1)*N:(j+2)*N]=eye
        M=M@K
        assert np.max(np.abs(M))<=1
    blocks=lambda i,j:M[i*N:(i+1)*N,j*N:(j+1)*N]
    assert np.array_equal(blocks(0,b-1),eye)
    # Independent explicit Schur elimination then descending block row shears.
    S=M[N:,:t*N].copy()-M[N:,(b-1)*N:b*N]@M[:N,:t*N]
    for i in range(t-1,0,-1):
        S[i*N:(i+1)*N,:]-=factors[i]@S[(i-1)*N:i*N,:]
    P=np.eye(N,dtype=np.int64)
    for X in factors:P=P@X
    exp=Counter({1:N})
    for j,X in enumerate(factors):
        for i in range(t):
            a=S[i*N:(i+1)*N,j*N:(j+1)*N]
            assert np.array_equal(a,-P@X if i==j else np.zeros((N,N),dtype=np.int64))
        hist=Counter({1:1})
        for i,B in enumerate(bs):
            z=snf_counts(B*B if i==j else B)
            assert all(valuation(x,ell)==x for x in z)
            nxt=Counter()
            for a,c in hist.items():
                for v,m in z.items():nxt[a*v]+=c*m
            hist=nxt
        exp.update(hist)
    assert sum(exp.values())==b*N
    return Matrix(M.tolist()),exp

def replay(p,q,M,h=1):
    P=p*p;Q=q*q;n=M.rows
    assert n<=P and n*h<=Q and h<=P-1
    counts=Counter()
    for j in range(h):
        for s in range(n):
            F0=j*n+s;row=[int(x) for x in M[s,:]]
            rels=[];seen=set()
            localvars=[('L',i) for i in range(n)]+[('Y',i) for i in range(1,n)]
            xvars=[('X',i) for i in range(n)]
            for i,a in enumerate(row):
                for u,v in [(i,j if a==1 else P-1),((i+1)%n,j if a==-1 else P-1)]:
                    x=i*P+v;y=F0*Q+u
                    assert (x,y) not in seen;seen.add((x,y))
                    xx=loc(x,p);yy=loc(y,q);xy=tuple(crt(a,b,P,Q) for a,b in zip(xx,yy))
                    assert tuple(z%P for z in xy)==xx and tuple(z%Q for z in xy)==yy
                    D=xy[0]%p+p*(xy[1]%p);F1=xy[0]%q+q*(xy[1]%q)
                    assert D==i and F1==F0
                    z={('L',D):-1}
                    if u:z[('Y',u)]=1
                    if v==j:z[('X',D)]=1
                    rels.append(z);counts['points']+=1
            counts['pivots']+=eliminate_sparse(rels,localvars,xvars,row);counts['rows']+=1
    assert counts['points']==counts['pivots']+counts['rows']
    return counts

if __name__=='__main__':
    for ell,d in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(5,2),(5,3)]:
        B,_=design(ell,d)
    print("symmetric scalar augmentation 9 exact designs PASS",flush=True)
    entries=local=integer=0;data={}
    for ell,dims in [(2,[3]),(2,[3,3]),(2,[3,3,2]),(2,[3,2,2,2]),(3,[2,2]),(3,[3,2]),(3,[3,3])]:
        M,ex=block_product(ell,dims)
        # Local elimination needs a modulus strictly bigger than all valuations.
        maxe=0;v=max(ex)
        while v>1:v//=ell;maxe+=1
        assert local_smith(M,ell,maxe+2)==ex
        local+=1
        if M.rows<=108:
            assert snf_counts(M)==ex;integer+=1
        data[(ell,tuple(dims))]=(M,ex);entries+=M.rows*M.cols
        print('signed product',ell,dims,'size',M.rows,'Smith',sorted(ex.items()),flush=True)
    print('signed entries',entries,'local Smith',local,'integer Smith',integer,'PASS',flush=True)
    total=Counter()
    for p,q,ell,dims,h in [(11,127,2,[3,3],1),(17,293,2,[3,3,2],1),(11,127,3,[3,2],1)]:
        M,ex=data[(ell,tuple(dims))]
        counts=replay(p,q,M,h);total.update(counts)
        print('physical grid',p*p,q*q,ell,dims,'copies',h,dict(counts),flush=True)
    print('actual CRT total',dict(total),'PASS',flush=True)
