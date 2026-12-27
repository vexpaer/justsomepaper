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

from scipy.sparse import csr_matrix,eye,kron,bmat
def sp(A):return csr_matrix(np.array(A.tolist(),dtype=np.int64))
def clean(A):
    A=A.tocsr();A.eliminate_zeros();return A
def equal(A,B):return clean(A-B).nnz==0
def check(l,d,m):
    B,_=design(l,d)
    B=sp(B);k=B.shape[0];N=k**m;s=l**(d-2)
    I=eye(N,format='csr',dtype=np.int64)
    X=[]
    for j in range(m):
        z=csr_matrix([[1]],dtype=np.int64)
        for i in range(m):z=kron(z,B if i==j else eye(k,format='csr',dtype=np.int64),format='csr')
        X.append(z)
    Z=csr_matrix((N,N),dtype=np.int64)
    rows=[[I]+X]
    for i in range(m):
        rows.append([X[i]]+[Z if j==i else clean(X[i]@X[j]) for j in range(m)])
    M=bmat(rows,format='csr')
    assert set(M.data)<={-1,1}
    # independently eliminate columns/rows in literal unit corner
    for i in range(m):
        for j in range(m):assert equal(rows[i+1][j+1]-X[i]@X[j],-s*I if i==j else Z)
    if M.shape[0]<=120:
        a=Matrix(M.toarray().tolist());assert snf_counts(a)==Counter({1:N,s:m*N})
    print('design',l,d,m,'n',M.shape[0],'rank',m*N,'factor',s,'signed nnz',M.nnz,flush=True)
    return M
count=0
for l,d,m in [(2,3,1),(2,4,1),(3,3,1),(5,3,1),(2,3,2),(2,3,3),(2,3,4),(3,3,2),(2,4,2),(2,5,2),(3,4,2)]:
    M=check(l,d,m);count+=M.nnz
print('signed nonzeros checked',count)
for l,d,m,p,q,sel in [(2,3,2,11,13,None),(3,3,2,23,29,[0,1,19,431]),(2,3,3,31,37,[0,1,23,863])]:
    M=check(l,d,m)
    print('CRT replay',p,q,replay(p,q,M,selected=sel),flush=True)
# exact composite: two independent matrices with common rank 2/3.
# tensor their diagonal Smith lists: two primes have the same nonunit multiplicity.
for n1,n2 in [(108,432),(54,96),(12,18)]:
    assert n1%3==n2%3==0
    a=Counter({1:n1*n2//9,2:2*n1*n2//9,3:2*n1*n2//9,6:4*n1*n2//9})
    assert expected_snf(a,[2,3])==Counter({1:n1*n2//3,6:2*n1*n2//3})
print('composite alignment PASS')

def field_mul(x,y,q):
    if q==4:
        z=0
        while y:
            if y&1:z^=x
            x<<=1
            if x&4:x^=7
            y>>=1
        return z
    return x*y%q
def field_add(x,y,q):return x^y if q==4 else (x+y)%q
def line_star(l,d,fields,groups):
    B,_=design(l,d);k=B.rows;L=prod(fields);assert L%k==0
    # direct product ring enumeration
    R=list(product(*(range(f) for f in fields)));lookup={x:i for i,x in enumerate(R)}
    C=kron(eye(L//k,format='csr',dtype=np.int64),sp(B),format='csr')
    assert equal(C@C,l**(d-2)*eye(L,dtype=np.int64,format='csr'))
    N=L*L;s=l**(d-2);r=len(groups);m=sum(groups);I=eye(N,format='csr',dtype=np.int64);Z=csr_matrix((N,N),dtype=np.int64)
    X=[];lines=[]
    # vertical, then y = a x + b, pairwise differing slopes
    for j in range(max(groups)):
        parts=[]
        for b in range(L):
            part=[]
            for t in range(L):
                if j==0:x,y=b,t
                else:
                    x=t;y=lookup[tuple(field_add(field_mul(j-1,v,f),w,f) for v,w,f in zip(R[t],R[b],fields))]
                part.append(x*L+y)
            parts.append(part)
        assert len(set(sum(parts,[])))==N
        for old in lines:
            # independent line intersection census
            assert all(len(set(a)&set(b))==1 for a in old for b in parts)
        lines.append(parts)
        xrow=[];xcol=[];xval=[];coo=C.tocoo()
        for part in parts:
            xrow.extend(part[i] for i in coo.row);xcol.extend(part[j] for j in coo.col);xval.extend(coo.data)
        A=csr_matrix((xval,(xrow,xcol)),shape=(N,N),dtype=np.int64)
        assert equal(A@A,s*I)
        X.append(A)
    Ms=[]
    for size in groups:
        rows=[[I]+X[:size]]
        for i in range(size):
            rows.append([X[i]]+[Z if i==j else clean(X[i]@X[j]) for j in range(size)])
        for row in rows:
            for B0 in row:assert set(B0.data)<={-1,1}
        for i in range(size):
            for j in range(size):assert equal(rows[i+1][j+1]-X[i]@X[j],-s*I if i==j else Z)
        Ms.append(bmat(rows,format='csr'))
    from scipy.sparse import block_diag
    M=block_diag(Ms,format='csr')
    if M.shape[0]<=150:assert snf_counts(Matrix(M.toarray().tolist()))==Counter({1:r*N,s:m*N})
    print('orthogonal line star',l,d,fields,groups,'n',M.shape[0],'rank',m*N,'s',s,'nonzeros',M.nnz,'line intersections',max(groups)*(max(groups)-1)*L*L//2,flush=True)
    return M
for args in [(2,3,(2,3),[2]),(2,3,(2,3),[3]),(2,3,(2,3),[2,1]),(2,3,(4,3),[4]),(2,3,(4,3),[3,2]),(2,4,(4,7),[5]),(3,3,(4,3),[4])]:
    M=line_star(*args)
for args,p,q,sel in [((2,3,(2,3),[3]),13,17,None),((2,3,(4,3),[4]),29,31,[0,1,359,719]),((2,3,(2,3),[2,1]),17,19,[0,1,179])]:
    M=line_star(*args)
    print('orthogonal CRT replay',p,q,replay(p,q,M,selected=sel),flush=True)
