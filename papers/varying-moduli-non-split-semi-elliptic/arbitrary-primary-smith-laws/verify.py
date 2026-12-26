#!/usr/bin/env python3
"""Exact sliding-window Schur elimination, signed matrix and CRT checks."""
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

def replay(p,q,M,h=1,selected=None):
    P=p*p;Q=q*q;n=M.shape[0]
    assert n<=P and n*h<=Q and h<=P-1
    counts=Counter()
    for j in range(h):
        for s in (range(n) if selected is None else selected):
            F0=j*n+s;row=[int(x) for x in (M[s,:].toarray()[0] if hasattr(M[s,:], "toarray") else M[s,:])]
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

# Independent exact polynomial ring over Z (not relying on numerical rank).
def add(a,b):
    c=a.copy()
    for k,v in b.items():
        c[k]=c.get(k,0)+v
        if not c[k]:del c[k]
    return c

def neg(a):return {k:-v for k,v in a.items()}
def mul(a,b):
    c={}
    for k,v in a.items():
        for l,w in b.items():
            t=tuple(x+y for x,y in zip(k,l));c[t]=c.get(t,0)+v*w
    return {k:v for k,v in c.items() if v}
def poly_window(b,m):
    r=b-m;one={(0,)*m:1};Z={};P=[[one if i==j else Z for j in range(b)] for i in range(b)]
    for j in range(m):
        X={tuple(int(i==j) for i in range(m)):1}
        A=[[mul(P[i][k],X) for k in range(b)] for i in range(b)]
        for i in range(b):
            for k in range(j,j+r):A[i][k+1]=add(A[i][k+1],P[i][k])
        P=A
    assert all(sum(e)==m+i-j for i in range(b) for j in range(b) for e in P[i][j])
    for i in range(r):
        for j in range(r):
            if i<=j:assert P[i][m+j]==(one if i==j else Z)
    # Literal unit elimination in original matrix, preserving the left residual block.
    P=[[x.copy() for x in row] for row in P]
    for j in range(r):
        k=m+j
        assert P[j][k]==one
        for i in range(b):
            if i==j:continue
            a=P[i][k]
            P[i]=[add(x,neg(mul(a,y))) for x,y in zip(P[i],P[j])]
    K=[row[:m] for row in P[r:]]
    for i in range(m):
        for j in range(m):
            q=K[i][j]
            if i<j:assert not q
            if i==j:assert q=={tuple(1+r*int(t==i) for t in range(m)):(-1)**r}
            assert all(sum(e)==b+i-j for e in q)
            # Every term contains a repeated variable: mod ell, X_j^2=0.
            assert all(max(e)>=2 for e in q)
    return sum(len(q) for row in K for q in row)

from scipy.sparse import csr_matrix,eye,kron,bmat
import numpy as np
def sparse(A):
    return csr_matrix(np.array(A.tolist(),dtype=np.int64)) if hasattr(A,'tolist') else csr_matrix(A,dtype=np.int64)
def clean(A):
    A=A.tocsr();A.eliminate_zeros();return A
def maxabs(A):return max(abs(int(x)) for x in A.data) if A.nnz else 0
def eq(A,B):return clean(A-B).nnz==0
def mm(A,B):
    assert maxabs(A)*maxabs(B)*A.shape[1]<2**63
    return clean(A@B)
def window(B,b,m,ell,d):
    r=b-m; s=ell**(d-2)
    C=bmat([[None,B],[B,None]],format='csr',dtype=np.int64)
    k=C.shape[0];assert not C.diagonal().any() and maxabs(C)<=1
    assert eq(mm(C,C),s*eye(k,dtype=np.int64,format='csr'))
    N=k**m;I=eye(N,dtype=np.int64,format='csr');Xs=[]
    for j in range(m):
        x=csr_matrix([[1]],dtype=np.int64)
        for i in range(m):x=kron(x,C if i==j else eye(k,dtype=np.int64,format='csr'),format='csr')
        Xs.append(x)
    A=eye(b*N,dtype=np.int64,format='csr')
    Ib=eye(b,dtype=np.int64,format='csr')
    for j,X in enumerate(Xs):
        T=csr_matrix((np.ones(r,dtype=np.int64),(list(range(j,j+r)),list(range(j+1,j+r+1)))),shape=(b,b))
        A=mm(A,kron(Ib,X,format='csr')+kron(T,I,format='csr'));assert maxabs(A)<=1
    blocks=[[A[i*N:(i+1)*N,j*N:(j+1)*N].tocsr() for j in range(b)] for i in range(b)]
    for j in range(r):
        p=m+j;assert eq(blocks[j][p],I)
        for i in range(b):
            if i==j:continue
            z=blocks[i][p]
            if z.nnz:blocks[i]=[clean(x-mm(z,y)) for x,y in zip(blocks[i],blocks[j])]
    L=I
    for X in Xs:L=mm(L,X)
    for i in range(m):
        for j in range(m):
            v=blocks[r+i][j]
            if i<j:assert not v.nnz
            if i==j:
                T=L
                for t in range(r):T=mm(T,Xs[i])
                assert eq(v,(-1)**r*T)
            assert not any(v.data%ell)
    K=bmat([row[:m] for row in blocks[r:]],format='csr')
    return A,K,N

# Independently compute p-adic elementary divisor exponents modulo p^K.
def ls_nf(A,p,K):
    mod=p**K;assert mod<2**30
    a=np.array(A.toarray(),dtype=np.int64)%mod;ex=[];e=0
    while len(a):
        w=np.argwhere(a%p)
        if not len(w):
            assert mod>p
            a//=p;mod//=p;e+=1;continue
        i,j=map(int,w[0]);a[[0,i]]=a[[i,0]];a[:,[0,j]]=a[:,[j,0]]
        u=(a[1:,0]*pow(int(a[0,0]),-1,mod))%mod
        a=(a[1:,1:]-u[:,None]*a[0,1:][None,:])%mod;ex.append(e)
    return Counter(ex)

def test_mixtures():
    # Explicit common-mean finite-law two-point decomposition using transports.
    from fractions import Fraction as F
    law={F(0):F(1,5),F(1,3):F(3,5),F(1):F(1,5)}
    mean=sum(x*w for x,w in law.items());assert mean==F(2,5)
    low={x:(mean-x)*w for x,w in law.items() if x<mean}
    high={x:(x-mean)*w for x,w in law.items() if x>mean}
    out=Counter();mix=F(0)
    for x in list(low):
        for y in list(high):
            t=min(low[x],high[y]);low[x]-=t;high[y]-=t
            if t:
                a=t/(mean-x);b=t/(y-mean);w=a+b
                assert (a*x+b*y)/w==mean
                out[x]+=a;out[y]+=b;mix+=w
    assert mix==1 and dict(out)==law and all(z==0 for z in list(low.values())+list(high.values()))
    # Direct-sum rounding with heterogeneous sizes, total and rank weight checked.
    target=[F(1,3),F(2,3)];size=[121,317];W=10**6
    copies=[int(t*W/n) for t,n in zip(target,size)]
    rest=W-sum(c*n for c,n in zip(copies,size));assert 0<=rest<sum(size)
    assert sum(abs(F(c*n,W)-t) for c,n,t in zip(copies,size,target))==F(rest,W)
    print('Mean-preserving finite law and heterogeneous direct-sum allocation PASS')

if __name__=='__main__':
    checks=Counter()
    for b in range(2,11):
        for m in range(1,b):checks['polynomial_templates']+=1;checks['residual_monomials']+=poly_window(b,m)
    print('Exact symbolic Schur templates',dict(checks),flush=True)
    # Walsh is a signed scalar-square control, while the projective examples
    # use actual point-hyperplane augmentation matrices.
    data={}
    for kind,ell,d,b,m in [('walsh',2,3,3,2),('walsh',2,3,5,3),('walsh',2,3,7,4),('walsh',2,3,8,5),('projective',2,3,3,2),('projective',3,3,4,1),('projective',2,4,5,1)]:
        B=sparse(design(ell,d)[0]) if kind=='projective' else csr_matrix([[1,1],[1,-1]],dtype=np.int64)
        A,K,N=window(B,b,m,ell,d);data[kind,b,m]=A
        checks['signed_positions']+=A.shape[0]**2;checks['signed_nonzeros']+=A.nnz
        checks['matrix_templates']+=1
        if A.shape[0]<=500:
            ex=ls_nf(K,ell,2*b*(d-2)+4);assert sum(ex.values())==m*N and ex[0]==0
            assert sum(e*c for e,c in ex.items())*2==b*(d-2)*m*N
            checks['local_smith']+=1
            if A.shape[0]<=90:
                D=smith_normal_form(Matrix(A.toarray().tolist()),domain=ZZ)
                vals=Counter(abs(int(D[i,i])) for i in range(D.rows))
                target=Counter({1:(b-m)*N});target.update({ell**e:c for e,c in ex.items()})
                assert vals==target;checks['integer_smith']+=1
            print(kind,b,m,'size',A.shape[0],'exact positive primary list',dict(sorted(ex.items())),flush=True)
    print('Signedness and Schur/Smith checks',dict(checks),flush=True)
    test_mixtures()
    A=data['walsh',3,2];print('Full CRT (rank 2/3)',dict(replay(7,11,A)),flush=True)
    A=data['walsh',5,3];print('Selected CRT (rank 3/5)',dict(replay(19,23,A,selected=[0,1,2,63,64,100,159,250,318,319])),flush=True)
    print('ALL CHECKS PASSED')
