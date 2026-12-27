#!/usr/bin/env python3
"""Exact independent certificates for common matrix-product subspaces.
Uses integer Bareiss elimination (cores) and prime-field elimination (extensions).
No third-party packages.
"""
from itertools import product

def zeros(n): return [[0]*n for _ in range(n)]

def add(a,i,j,v,eps):
    a[i][j]+=v
    if i!=j:a[j][i]+=eps*v

def core(n,eps,spec):
    result=[]
    for i,extra in enumerate(spec):
        a=zeros(n)
        if i<n-1:add(a,i+1,0,1,eps)
        for j,k,v in extra:add(a,j,k,v,eps)
        result.append(a)
    return result

def star(n,i,eps):
    a=zeros(n);add(a,i,0,1,eps);return a

def flatten(a):return [x for r in a for x in r]

def mm(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(a))) for j in range(len(a))] for i in range(len(a))]

def prod_rows(S):
    return [flatten(mm(a,b)) for a,b in product(S,repeat=2)]

def bareiss(M):
    A=[r[:] for r in M];n=len(A);sign=1;prev=1
    if n==0:return 1
    for i in range(n-1):
        pivot=next((j for j in range(i,n) if A[j][i]),None)
        if pivot is None:return 0
        if pivot!=i:A[i],A[pivot]=A[pivot],A[i];sign=-sign
        pi=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                x=A[j][k]*pi-A[j][i]*A[i][k]
                assert x%prev==0
                A[j][k]=x//prev
            A[j][i]=0
        prev=pi
    return sign*A[-1][-1]

def rank_mod(M,p):
    if not M:return 0
    A=[[x%p for x in r] for r in M];n=len(A);m=len(A[0]);r=0
    for c in range(m):
        pivot=next((j for j in range(r,n) if A[j][c]),None)
        if pivot is None:continue
        A[r],A[pivot]=A[pivot],A[r];u=pow(A[r][c],-1,p)
        for i in range(r+1,n):
            v=A[i][c]*u%p
            if v:
                for j in range(c,m): A[i][j]=(A[i][j]-v*A[r][j])%p
        r+=1
        if r==n:break
    return r

SYMMETRIC3=[[(1,1,-1)],[(1,2,-1),(2,2,1),(1,1,1)],[(1,2,1)]]
SKEW5=[[(1,2,-1)],[],[],[],[(1,2,1),(2,4,1),(3,4,1)]]
SKEW6=[[],[],[(2,4,-1)],[(3,5,-1)],[(2,5,-1)],[(2,5,1),(1,3,1)]]
CORES=[(3,1,SYMMETRIC3,1),(5,-1,SKEW5,2),(6,-1,SKEW6,-2)]
for n,eps,spec,want in CORES:
    S=core(n,eps,spec);M=prod_rows(S)
    assert bareiss(M)==want,(n,bareiss(M))
    M[-1][0]+=1
    assert bareiss(M)==want,(n,"cofactor")
    # Last row first column cofactor is zero, equivalent to affine constancy.
    assert bareiss([r[1:] for r in M[:-1]])==0
    print(f"core n={n}, eps={eps}, det={want}, cofactor=0")

def extend(S,n,eps):
    m=len(S);out=[zeros(n) for _ in S]
    for i,a in enumerate(S):
        for j in range(m):out[i][j][:m]=a[j]
    if eps==1:
        for i in range(m,n):out[-1][i][i]=1
    else:
        assert (n-m)%2==0
        for i in range(m,n,2):add(out[-1],i,i+1,1,-1)
    out.extend(star(n,i,eps) for i in range(m,n))
    return out

checks=0
for m,eps,spec,det in CORES:
    for n in range(m,13,1 if eps==1 else 2):
        rows=prod_rows(extend(core(m,eps,spec),n,eps))
        for p in [2,3,5,7,1009]:
            want=n*n-(eps==-1 and p==2)
            assert rank_mod(rows,p)==want,(m,n,eps,p)
            checks+=1
# base symmetric n=1,2 and skew n=3
assert bareiss([[1]])==1
assert abs(bareiss(prod_rows(core(2,1,[[],[(1,1,1)]]))))==1
assert abs(bareiss(prod_rows(core(3,-1,[[],[],[(1,2,1)]]))))==2

# Explicit same-space attainments in exceptional alternating n=4.
def F(i,j):
    a=zeros(4);add(a,i,j,1,-1);return a
def plus(a,b,s=1):
    return [[a[i][j]+s*b[i][j] for j in range(4)] for i in range(4)]
P=[plus(F(0,1),F(2,3)),plus(F(0,2),F(1,3),-1),plus(F(0,3),F(1,2))]
Q=[plus(F(0,1),F(2,3),-1),plus(F(0,2),F(1,3)),plus(F(0,3),F(1,2),-1)]
for k,want in enumerate([0,1,4,9,14,16,16]):
    if k<=3:S=[plus(P[i],Q[i]) for i in range(k)]
    else:
        s=k-3
        S=P[:s]+Q[:s]+[plus(P[i],Q[i]) for i in range(s,3)]
    assert len(S)==k
    for p in [3,5,7,1009]:
        assert rank_mod([flatten(a) for a in S],p)==k
        assert rank_mod(prod_rows(S),p)==want,(k,p,want)
        checks+=1
# All odd-characteristic basis and multiplication identities are integral.
Z=P+Q
I=[[int(i==j) for j in range(4)] for i in range(4)]
for U in (P,Q):
    for i in range(3):
        assert mm(U[i],U[i])==[[-x for x in r] for r in I]
        for j in range(i+1,3):
            assert plus(mm(U[i],U[j]),mm(U[j],U[i]))==zeros(4)
            target=U[3-i-j]
            assert mm(U[i],U[j]) in [target,[[-x for x in r] for r in target]]
for A,B in product(P,Q):assert mm(A,B)==mm(B,A)
grambasis=[flatten(I)]+[flatten(a) for a in Z]+[flatten(mm(a,b)) for a,b in product(P,Q)]
assert all(sum(x*y for x,y in zip(a,b))==4*(i==j) for i,a in enumerate(grambasis) for j,b in enumerate(grambasis))
# Hodge identity A(*A) scalar, checked as integral coefficient identity:
# diagonal basis evaluations and every polarized pair.
B=[F(0,1),F(0,2),F(0,3),F(1,2),F(1,3),F(2,3)]
H=[B[5],[[-x for x in r] for r in B[4]],B[3],B[2],[[-x for x in r] for r in B[1]],B[0]]
def scalar(a):return all(a[i][j]==(a[0][0] if i==j else 0) for i in range(4) for j in range(4))
for i in range(6):
    assert scalar(mm(B[i],H[i]))
    for j in range(i+1,6):assert scalar(plus(mm(B[i],H[j]),mm(B[j],H[i])))
# Explicit bases over F2. Their nonzero minors remain over every char-2 field.
W3=[[0,1,0,0,0,0],[0,0,1,0,1,1],[0,0,0,1,1,0]]
W4=[[1,0,0,0,0,1],[0,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,1]]
W5=[[1,0,1,0,0,0],[0,1,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]
def fromvec(v):return [[sum(v[k]*B[k][i][j] for k in range(6)) for j in range(4)] for i in range(4)]
for k,V,want in [(0,[],0),(1,W3[:1],1),(2,W3[:2],4),(3,W3,9),(4,W4,14),(5,W5,15),(6,[[int(i==j) for j in range(6)] for i in range(6)],15)]:
    S=[fromvec(v) for v in V]
    assert rank_mod(V,2)==k and rank_mod(prod_rows(S),2)==want
    checks+=1
print("PASS:",checks,"exact prime-field extension and exceptional attainments")

# Rectangular size-four classification over odd characteristic.
S=P+Q
for p,q in product(range(7),repeat=2):
    h=max(0,p+q-6)
    target=p*q-max(0,h*(h+1)//2-1)
    rows=[flatten(mm(a,b)) for a in S[:p] for b in S[6-q:]]
    for char in [3,5,7,1009]:
        assert rank_mod(rows,char)==target,(p,q,char,target)
print("PASS: 196 rectangular odd-prime verifications")
# One flag attains all rectangular pairs in characteristic two.
FLAG=[[int(x) for x in w] for w in ["011010","111001","100100","011001","011111","110111"]]
assert rank_mod(FLAG,2)==6
S=[fromvec(v) for v in FLAG]
for p,q in product(range(7),repeat=2):
    h=max(0,p+q-6)
    target=min(15,p*q-max(0,h*(h+1)//2-1))
    rows=[flatten(mm(a,b)) for a in S[:p] for b in S[:q]]
    assert rank_mod(rows,2)==target,(p,q,target)
print("PASS: all 49 rectangular pairs in characteristic two")

