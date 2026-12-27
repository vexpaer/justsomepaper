"""Exact finite checks for the multi-direction Tate-grid formula.
No floating point. The analytic proof is in paper.tex.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from math import gcd,lcm,comb
import random
rng=random.Random(130824)

def rank(rows,n=0):
    basis={}
    for row in rows:
        r=[F(x) for x in row]
        for j,b in sorted(basis.items()):
            if r[j]:
                q=r[j];r=[u-q*v for u,v in zip(r,b)]
        j=next((i for i,x in enumerate(r) if x),None)
        if j is not None:
            q=r[j];basis[j]=[v/q for v in r]
    return len(basis)

def primitive(m):
    g=gcd(*m)
    v=tuple(x//g for x in m)
    if next(x for x in v if x)<0:v=tuple(-x for x in v);g=-g
    return v,g

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def fiber(n,labels):
    groups=defaultdict(list)
    for j,(a,b,m) in enumerate(labels):
        v,k=primitive(m);groups[v].append((j,a,b,k))
    L=n*lcm(*(abs(k) for g in groups.values() for _,a,b,k in g))
    ncol=len(labels)
    rows=[];clean=[];total=0;checks=0
    for v,g in groups.items():
        local=[]
        for x,y in product(range(L),repeat=2):
            row=[F(1,k) if (k*x+L*a//n)%L==0 and (k*y+L*b//n)%L==0 else F(0) for j,a,b,k in g]
            if any(row):local.append((x,y,row))
        total+=rank(row for x,y,row in local)
        # Choose p>L directions, avoid all bad modular collinear pairs and p|L.
        p=next(p for p in [5,7,11,13,17,19,23,29,31,37] if p>len(groups) and L%p and all(
            any((v[i]*w[j]-v[j]*w[i])%p for i in range(len(v)) for j in range(i)) for w in groups if w!=v))
        # v has coprime coordinates so integer Bezout vector exists.
        u=next(u for u in product(range(-4,5),repeat=len(v)) if dot(v,u)==1)
        t=next(t for t in product(range(p),repeat=len(v)) if dot(v,t)%p==0 and all(dot(w,t)%p for w in groups if w!=v))
        for x,y,row in local:
            r=[F(0)]*ncol
            for (j,*_),entry in zip(g,row):r[j]=entry
            X=[p*x*z+L*w for z,w in zip(u,t)]
            Y=[p*y*z for z in u]
            direct=[]
            for a,b,m in labels:
                w,k=primitive(m)
                direct.append(F(1,k) if (dot(m,X)+L*p*a//n)%(L*p)==0 and (dot(m,Y)+L*p*b//n)%(L*p)==0 else F(0))
            assert direct==r
            checks+=ncol;rows.append(r);clean.append(direct)
    assert rank(rows)==rank(clean)==total
    return total, checks

D=[(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2)]
D3=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(1,-1,1)]
checks=0
for dim,dirs in [(2,D),(3,D3)]:
    for _ in range(30):
        n=rng.choice([3,4,5]);labels=[]
        for j in range(18):
            v=rng.choice(dirs);k=rng.choice([-3,-2,-1,1,2,3])
            R=(rng.randrange(n),rng.randrange(n),tuple(k*x for x in v))
            if R not in labels:labels.append(R)
        _,c=fiber(n,labels);checks+=c
assert fiber(3,[(1,0,v) for v in D])[0]==len(D)
# Each direction a full signed slope-one grid has n² independent columns.
assert fiber(3,[(a,b,v) for v in D[:3] for a,b in product(range(3),repeat=2)])[0]==27

# Exact lexicographic initial-term weight superiority, with n=3.
orders=0
for dim in range(1,5):
    for _ in range(250):
        terms=[tuple(rng.randrange(8) for _ in range(dim+1)) for __ in range(80)]
        p=min(terms); B=max(p)+1; T=2*B+2
        weights=[6*T**(dim-i) for i in range(dim)]+[1]
        for t in terms:
            if t>p:assert dot(weights,t)>dot(weights,p);orders+=1
        # Worst lex-later tail has all later coordinates zero.
        for i in range(dim):
            assert weights[i]>dot(weights[i+1:],p[i+1:])

# Exact cusp expansions: w=Q^(1/6), q=Q^(1/2)=w³.  T=2, s=(4,2).
K=90
zero=[F(0)]*(K+1)
one=zero.copy();one[0]=F(1)
def add(x,y):return [a+b for a,b in zip(x,y)]
def scale(c,x):return [c*a for a in x]
def mul(x,y):
    r=zero.copy()
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y[:K+1-i]):
                if b:r[i+j]+=a*b
    return r
def shift(x,i):return ([F(0)]*i+x)[:K+1]
def pw(x,n):
    r=one
    while n:
        if n&1:r=mul(r,x)
        n//=2
        if n:x=mul(x,x)
    return r
def inv(x):
    assert x[0]
    r=zero.copy();r[0]=1/x[0]
    for i in range(1,K+1):r[i]=-sum(x[j]*r[i-j] for j in range(1,i+1))/x[0]
    return r
A=zero.copy();B=one.copy()
for j in range(K+1):
    if 3*j*(j+1)<=K:A[3*j*(j+1)]=1
    if j and 3*j*j<=K:B[3*j*j]=2
lam=scale(16,shift(mul(pw(A,4),inv(pw(B,4))),3))
assert lam[3]==16
C=one.copy()
for r in range(1,K//3+1):C=add(C,scale(F(comb(2*r,r)**2,16**r),pw(lam,r)))
Cinv=inv(C)
def ur(s):
    I=zero.copy()
    for j in range(K+1):
        for k in range(K+1):
            h=2*s*(2*j+2*k+1)+k
            if 3*h>K:break
            coeff=F(comb(2*j,j)*comb(2*k,k),4**(j+k)*(2*j+2*k+1))
            I=add(I,scale(coeff,pw(lam,h)))
        if 6*s*(2*j+1)>K:break
    return scale(2,mul(I,Cinv)) # u_i=i*ur_i
u1,u2=ur(4),ur(2)
assert next(i for i,v in enumerate(u1) if v)==24 and next(i for i,v in enumerate(u2) if v)==12

def expi(u,q):
    rr=one.copy();ii=zero.copy();p=one
    for k in range(1,K//12+1):
        p=scale(F(q,k),mul(p,u))
        if k%4==1:ii=add(ii,p)
        elif k%4==2:rr=add(rr,scale(-1,p))
        elif k%4==3:ii=add(ii,scale(-1,p))
        else:rr=add(rr,p)
    return rr,ii
def Bt(m):
    u=add(scale(m[0],u1),scale(m[1],u2))
    rr=scale(F(-1,2),one);ii=zero.copy()
    for l in range(1,K//2+1):
        rp,ip=expi(u,l);rm,im=rp,scale(-1,ip)
        for j in range(0,K+1,6*l):
            if j+2*l<=K:rr=add(rr,scale(-1,shift(rp,j+2*l)));ii=add(ii,scale(-1,shift(ip,j+2*l)))
            if j+4*l<=K:rr=add(rr,shift(rm,j+4*l));ii=add(ii,shift(im,j+4*l))
    return rr,ii
vecs=[(one,zero)]+[Bt(m) for m in [(0,0),*D]]
rows=[[v[ch][j] for v in vecs] for j in range(K+1) for ch in range(2)]
r=rank(rows);assert r==8,(r, 'constant + 1 stationary + 6 moving')
minimum=next(i for i in range(K+1) if rank(rows[:2*(i+1)])==8)
print('PASS',60,'multidirection families;',checks,'exact clean-grid entries;',orders,'lex-order tests;')
print('Actual cusp expansion rank',r,'first full truncation',minimum,'through',K)
# Add three raw sigma columns, common vertical a=1, horizontal b=0.
# Normalize quadratic coefficient by (2πi)^2 and linear by 2πi.
# Serre h=2, n=3; scale existing moving/stationary linear columns by 2/3.
E=scale(F(-1,12),one)
for k in range(1,K//6+1):
    E[6*k]=2*sum(d for d in range(1,k+1) if k%d==0)
chars=[(zero,zero,one,zero)]+[(zero,zero,scale(F(2,3),re),scale(F(2,3),im)) for re,im in vecs[1:]]
for m in [(1,0),(0,1),(1,1)]:
    u=add(scale(m[0],u1),scale(m[1],u2))
    chars.append((scale(F(1,18),E),zero,zero,scale(F(1,3),mul(E,u))))
fullrows=[[v[ch][j] for v in chars] for j in range(K+1) for ch in range(4)]
assert rank(fullrows)==11
cutoff=next(j for j in range(K+1) if rank(fullrows[:4*(j+1)])==11)
print('Joint character rank incl. constant',rank(fullrows),'first full truncation',cutoff,'=> trdeg 10')
# Independent exact covariance identity for symmetric-square E2 vector.
# Work with arbitrary symbolic SL2 matrices via product of elementary shears.
import sympy as S
t,ee,A,u,z=S.symbols('t ee A u z')
M=S.Matrix([[1,u],[0,1]])*S.Matrix([[1,0],[z,1]])
a,b,c,d=M[0,0],M[0,1],M[1,0],M[1,1]
j=c*t+d;tp=(a*t+b)/j
rho=S.Matrix([[a*a,2*a*b,b*b],[a*c,a*d+b*c,b*d],[c*c,2*c*d,d*d]])
V=S.Matrix([t*t*ee+A*t,t*ee+A/2,ee])
ep=j*j*ee+A*c*j
Vp=S.Matrix([tp*tp*ep+A*tp,tp*ep+A/2,ep])
assert all(S.simplify(x)==0 for x in Vp-rho*V)
assert S.simplify(rho.det())==1
print('Mixed-weight E2 symmetric-square covariance and determinant PASS')
