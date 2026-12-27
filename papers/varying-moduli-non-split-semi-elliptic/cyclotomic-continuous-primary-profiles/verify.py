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



from scipy.sparse import csr_matrix, eye, kron, bmat, diags
from itertools import combinations
def sparse(A):return csr_matrix(np.array(A.tolist(),dtype=np.int64)) if hasattr(A,'tolist') else csr_matrix(A,dtype=np.int64)
def clean(A):
    A=A.tocsr();A.eliminate_zeros();return A
def maxabs(A):return max(abs(int(x)) for x in A.data) if A.nnz else 0
def eq(A,B):return clean(A-B).nnz==0
def mm(A,B):
    assert maxabs(A)*maxabs(B)*A.shape[1] < 2**63
    return clean(A@B)
def shift(b):
    return diags([1],[-1],shape=(b,b),dtype=np.int64,format='csr')
def negacyclic(b):
    c=b//2;Z=shift(c).tolil();Z[0,c-1]=-1
    return Z.tocsr()
def make_axes(B,b,m,s):
    C=bmat([[None,B],[B,None]],format='csr',dtype=np.int64)
    size=C.shape[0];assert not C.diagonal().any() and maxabs(C)<=1
    assert eq(mm(C,C),s*eye(size,dtype=np.int64,format='csr'))
    c=b//2;Z=negacyclic(b);Zpow=eye(c,dtype=np.int64,format='csr')
    N=size**m*c;Y=[]
    I=eye(N,dtype=np.int64,format='csr')
    for j in range(m):
        x=csr_matrix([[1]],dtype=np.int64)
        for a in range(m):
            x=kron(x,C if a==j else eye(size,dtype=np.int64,format='csr'),format='csr')
        Y.append(kron(x,Zpow,format='csr'));Zpow=mm(Zpow,Z)
    for i,Yi in enumerate(Y):
        T=I
        for _ in range(b):T=mm(T,Yi)
        assert eq(T,s**(b//2)*I)
        for Yj in Y[:i]:assert eq(mm(Yi,Yj),mm(Yj,Yi))
    return C,Y,I
def polynomial(B,b,m,s):
    C,Y,I=make_axes(B,b,m,s);N=I.shape[0];zero=csr_matrix((N,N),dtype=np.int64)
    # Monic coefficient product, check every partial coefficient really signed
    F=[I]
    for X in Y:
        G=[zero]*(len(F)+1)
        for i,A in enumerate(F):G[i]=clean(G[i]-mm(A,X));G[i+1]=clean(G[i+1]+A)
        assert max(maxabs(A) for A in G)<=1
        F=G
    assert eq(F[-1],I)
    # Independent full division by monic polynomial and recomposition
    h=s**(b//2);R=[-h*I]+[zero]*(b-1)+[I];G=[zero]*(b-m+1)
    for j in range(b,m-1,-1):
        G[j-m]=R[j]
        for i in range(m+1):R[j-m+i]=clean(R[j-m+i]-mm(G[j-m],F[i]))
    assert not any(A.nnz for A in R)
    for j in range(b+1):
        T=zero
        for a in range(len(F)):
            if 0<=j-a<len(G):T=clean(T+mm(F[a],G[j-a]))
        assert eq(T,(-h*I if j==0 else I if j==b else zero))
    # Independent quotient companion t action, t^b literally hI
    Cblocks=[[None]*m for _ in range(m)]
    for i in range(1,m):Cblocks[i][i-1]=I
    for i in range(m):Cblocks[i][-1]=-F[i]
    A=bmat(Cblocks,format='csr',dtype=np.int64);J=eye(m*N,dtype=np.int64,format='csr')
    T=J
    for _ in range(b):T=mm(T,A)
    assert eq(T,h*J)
    # Full signed block matrix; literal Frobenius sparsity count
    Z=eye(b,dtype=np.int64,format='csr');S=shift(b)
    M=csr_matrix((b*N,b*N),dtype=np.int64)
    for A in F:
        M=clean(M+kron(Z,A,format='csr'));Z=mm(Z,S)
    assert maxabs(M)<=1
    from math import comb
    c=b//2;n0=C.shape[0];nnz=C.nnz
    assert M.nnz==sum(comb(m,j)*(b-m+j)*c*n0**(m-j)*nnz**j for j in range(m+1))
    # Each residual order is h; exact local and full Smith whenever practical.
    predicted=Counter({1:(b-m)*N,h:m*N})
    return M,predicted

if __name__=='__main__':
    counts=Counter();data={}
    for name,ell,d,b,m in [
        ('projective',2,3,2,1),('projective',2,3,4,1),('projective',3,3,4,1),
        ('projective',2,3,4,2),('walsh',2,3,4,2),('walsh',2,3,8,3),
        ('walsh',2,3,8,4),('walsh',2,3,16,3)]:
        if name=='projective':B=sparse(design(ell,d)[0])
        else:B=csr_matrix([[1,1],[1,-1]],dtype=np.int64)
        M,pred=polynomial(B,b,m,ell**(d-2));data[(name,ell,d,b,m)]=(M,pred)
        counts['signed_entries']+=M.shape[0]**2;counts['nonzero_entries']+=M.nnz;counts['exact_polynomial_and_companion_identities']+=1
        if M.shape[0]<=192:
            A=Matrix(M.toarray().tolist());assert snf_counts(A)==pred
            assert local_smith(A,ell,(d-2)*(b//2)+2)==pred
            counts['direct_smith']+=1;counts['local_smith']+=1
        print(name,ell,d,b,m,'size',M.shape[0],'nonzeros',M.nnz,'Smith target',sorted(pred.items()),flush=True)
    print('matrix checks',dict(counts),'PASS',flush=True)
    M,pred=data[('projective',2,3,4,1)]
    M=Matrix(M.toarray().tolist());r1=replay(11,127,M,h=2)
    print('full projective physical grid',dict(r1),flush=True)
    M,pred=data[('walsh',2,3,8,3)]
    n=M.shape[0];selected=[0,1,2,3,n//3,n//2,n-2,n-1]
    r2=replay(47,229,M,h=1,selected=selected)
    print('new 3/8 rank actual physical grid selected eight rows only',dict(r2),flush=True)
    print('ALL CHECKS PASS',flush=True)
