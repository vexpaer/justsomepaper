#!/usr/bin/env python3
"""Exact Gram rank and p-adic perturbation certificates, standard library."""
from fractions import Fraction as F
from itertools import product,combinations
from math import gcd
from random import Random
from collections import Counter

def val(x,p):
    x=F(x)
    if not x:return 10**9
    u,v=abs(x.numerator),x.denominator
    a=0
    while u%p==0:a+=1;u//=p
    while v%p==0:a-=1;v//=p
    return a

def vpiv(A,p):
    A=[list(map(F,r)) for r in A];n=len(A);out=[]
    for i in range(n):
        u,v=min(product(range(i,n),repeat=2),key=lambda x:val(A[x[0]][x[1]],p))
        if not A[u][v]:return None
        A[i],A[u]=A[u],A[i]
        for row in A:row[i],row[v]=row[v],row[i]
        d=A[i][i];out.append(val(d,p))
        for j in range(i+1,n):
            m=A[j][i]/d
            for k in range(i+1,n):A[j][k]-=m*A[i][k]
            A[j][i]=0
    assert out==sorted(out)
    return out

def rank(A):
    A=[list(map(F,r)) for r in A];h=len(A);w=len(A[0]);i=0
    for j in range(w):
        v=next((v for v in range(i,h) if A[v][j]),None)
        if v is None:continue
        A[i],A[v]=A[v],A[i];d=A[i][j]
        for v in range(i+1,h):
            m=A[v][j]/d
            for l in range(j+1,w):A[v][l]-=m*A[i][l]
            A[v][j]=0
        i+=1
        if i==h:break
    return i

def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)]for row in A]
def tr(A):return list(zip(*A))
def add(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(x,y)]for x,y in zip(A,B)]
def eye(n,c=1):return [[c*int(i==j)for j in range(n)]for i in range(n)]
def scl(A,c):return [[c*x for x in row]for row in A]
def diag(d):return [[d[i]*int(i==j)for j in range(len(d))]for i in range(len(d))]
def discrepancy(x,y,limit=None):
    ts=set(x+y)
    if limit is not None:ts={t for t in ts if t<limit}
    return max([abs(sum(a<=t for a in x)-sum(b<=t for b in y))for t in ts]+[0])
def bound(h,r,a,b):
    if b==0:return r
    if b<a:return max(r,abs(r-h))
    if b==a:return abs(r-h)
    if b<2*a:return max(h,abs(r-h))
    if b==2*a:return h
    return h+r

# Independent 3x3 determinantal divisors.
def det3(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def snf3(A):
    d=abs(det3(A))
    if not d:return None
    f=gcd(*(abs(x)for row in A for x in row))
    g=gcd(*(abs(A[i][k]*A[j][l]-A[i][l]*A[j][k])for i,j in combinations(range(3),2)for k,l in combinations(range(3),2)))
    assert g%f==0 and d%g==0
    return [f,g//f,d//g]

count=Counter()
for xs in product((-1,0,1),repeat=9):
    A=[xs[i*3:i*3+3]for i in range(3)];S=snf3(A);count['signed matrices']+=1
    if S is None:continue
    for p in (2,3):
        x=[val(s,p) for s in S]
        assert vpiv(A,p)==x
        count['Smith checks']+=1
        a=x[-1];r=x.count(a);h=x.count(0)
        if a==0 or h==0 or r+h!=3:continue
        count['nontrivial homocyclic']+=1
        G=mm(A,tr(A))
        for c in (1,p,p**a,p**(a+1),p**(2*a),p**(2*a+1)):
            b=val(c,p);k=rank(sub(G,eye(3,c)))
            y=sorted(b-z for z in x)
            assert discrepancy(x,y)==bound(h,r,a,b)<=k
            count['Gram rank checks']+=1
            if k==bound(h,r,a,b):count['equal bounds']+=1
print('signed exact',dict(count),flush=True)

rng=Random(20261226)
def rnd(n,m,K=3):return [[rng.randint(-K,K)for j in range(m)]for i in range(n)]
def uni(n):
    M=eye(n)
    for _ in range(3*n):
        i,j=rng.sample(range(n),2);c=rng.randint(-2,2)
        M[i]=[x+c*y for x,y in zip(M[i],M[j])]
    return M

# General perturbation with negative and positive Smith exponents.
checks=Counter()
for _ in range(2200):
    n=rng.randrange(2,8);p=rng.choice((2,3,5))
    ex=sorted(rng.randrange(-4,6)for i in range(n))
    X=mm(mm(uni(n),diag([F(p)**e for e in ex])),uni(n))
    assert vpiv(X,p)==ex
    k=rng.randrange(n+1)
    R=mm(rnd(n,k),rnd(k,n))if k else eye(n,0)
    R=scl(R,F(p)**rng.randrange(-3,4))
    m=rng.randrange(-3,6);E=scl(rnd(n,n),F(p)**m)
    Y=sub(sub(X,R),E);y=vpiv(Y,p)
    if y is None:continue
    d=discrepancy(ex,y,m)
    assert d<=rank(R)<=k
    checks['noisy perturbations']+=1
    checks['thresholds']+=len({t for t in ex+y if t<m})
    Y=sub(X,R);y=vpiv(Y,p)
    if y is not None:
        assert discrepancy(ex,y)<=rank(R)
        checks['exact perturbations']+=1
print('local perturbations',dict(checks),flush=True)

# Structured exact profile: arbitrary p^a and unimodular metric with determinant ±1,
# then approximate Gram correction by its truncation mod p^m.
checks=Counter()
for _ in range(800):
    n=rng.randrange(2,9);p=rng.choice((2,3,5));a=rng.randrange(1,5);h=rng.randrange(1,n);r=n-h
    A=mm(mm(uni(n),diag([1]*h+[p**a]*r)),uni(n));T=uni(n)
    x=vpiv(A,p);assert x==[0]*h+[a]*r;assert vpiv(T,p)==[0]*n
    b=rng.randrange(2*a+3);c=p**b*rng.choice((-1,1,p+1))
    M=sub(mm(A,tr(A)),scl(T,c));y=sorted(b-z for z in x);assert rank(M)>=bound(h,r,a,b)==discrepancy(x,y)
    checks['exact metric']+=1
    for m in (max(1,b),b+1,a+1,2*a+1):
        mod=p**m;R=[[z%mod for z in row]for row in M];E=sub(M,R);assert all(z%mod==0 for row in E for z in row)
        assert rank(R)>=discrepancy(x,y,m-a)
        checks['modular metrics']+=1
print('Gram metrics',dict(checks),flush=True)

# Projective augmentation actual arithmetic: symmetry of list and rank-two Gram correction.
checks=Counter()
for p,d in ((2,3),(2,4),(2,5),(3,3),(3,4),(5,3)):
    points=[(0,)*j+(1,)+w for j in range(d) for w in product(range(p),repeat=d-j-1)]
    v=len(points);A=[[int(sum(x*y for x,y in zip(P,Q))%p==0)for Q in points]for P in points]
    u=[row[-1]for row in A[:-1]];B=[[x-y for x in row[:-1]]for row,y in zip(A[:-1],u)]
    s=p**(d-2);q=sum(A[0]);g=sum(x*y for x,y in zip(A[0],A[1]))
    E=[[g-q*(u[i]+u[j])+v*u[i]*u[j]for j in range(v-1)]for i in range(v-1)]
    assert sub(mm(B,tr(B)),eye(v-1,s))==E
    assert rank(E)<=2
    x=vpiv(B,p);assert x==sorted(d-2-z for z in x)
    checks['designs']+=1;checks['Gram entries']+=(v-1)**2
print('design arithmetic',dict(checks),flush=True)
A=[[1,1,1],[1,-1,1],[1,1,-1]]
assert snf3(A)==[1,2,2] and rank(sub(mm(A,tr(A)),eye(3,4)))==1
print('sharp example and all checks PASS')
