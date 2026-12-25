"""Exact integer checks for R272; not an enumeration of SICs."""
from itertools import product
from math import gcd,isqrt
def mul(a,b,m):
    x,y,z,w=a;u,v,s,t=b
    return ((x*u+y*s)%m,(x*v+y*t)%m,(z*u+w*s)%m,(z*v+w*t)%m)
def power(a,n,m):
    b=(1,0,0,1)
    while n:
        if n&1:b=mul(b,a,m)
        n>>=1
        if n:a=mul(a,a,m)
    return b
I=(1,0,0,1)
def det(a):return a[0]*a[3]-a[1]*a[2]
def sl2(p):
    for a,b,c in product(range(p),repeat=3):
        if a:yield (a,b,c,(1+b*c)*pow(a,-1,p)%p)
        elif (-b*c)%p==1:
            for d in range(p):yield (a,b,c,d)
def lifts(f,p):
    co=(f[3],-f[2],-f[1],f[0])
    j=next(i for i,x in enumerate(co) if x%p)
    rest=[i for i in range(4) if i!=j]
    constant=(1-det(f))//p
    assert (1-det(f))%p==0
    for vals in product(range(p),repeat=3):
        v=[0]*4
        for i,x in zip(rest,vals):v[i]=x
        v[j]=(constant-sum(co[i]*v[i] for i in rest))*pow(co[j]%p,-1,p)%p
        yield tuple(f[i]+p*v[i] for i in range(4))
count=0
for p in [5,7,11,13]:
    for f in sl2(p):
        if f==I or (f[0]+f[3]-2)%p:continue
        for g in lifts(f,p):
            assert det(g)%(p*p)==1
            gp=power(g,p,p*p)
            predicted=tuple((I[i]+p*(f[i]-I[i]))%(p*p) for i in range(4))
            assert gp==predicted and gp!=I
            count+=1
print("all mod-p^2 unipotent lifts:", count)
central=0
for p in [5,7,11,13]:
    for g in sl2(p):
        if (g[0]+g[3])%p in [2%p,(-2)%p]:continue
        # commutation kernel in traceless matrices: solve linear equations by enumeration for p<=13
        n=0
        for a,b,c in product(range(p),repeat=3):
            x=(a,b,c,-a%p)
            if mul(x,g,p)==mul(g,x,p):n+=1
        assert n==p
        central+=1
print("traceless centralizer matrices:",central)
def sieve(n):
    sp=list(range(n+1))
    for i in range(2,isqrt(n)+1):
        if sp[i]==i:
            for j in range(i*i,n+1,i):
                if sp[j]==j:sp[j]=i
    return sp
N=200000
sp=sieve(N)
def fac(n):
    a=[]
    while n>1:
        p=sp[n];e=0
        while n%p==0:n//=p;e+=1
        a.append((p,e))
    return a
def vp(n,p):
    k=0
    while n%p==0:k+=1;n//=p
    return k
def divs(n):
    ds=[1]
    for p,e in fac(n):
        ds=[a*p**j for a in ds for j in range(e+1)]
    return ds
total=coupled=one=multi=balanced=plus_eq=minus_eq=0
for d in range(17,N+1,2):
    for p,e in fac(d):
        if p<5 or e<2:continue
        L=p**e;D=d//L
        if not(3<=D<L) or L==D+2:continue
        assert isqrt(d+1)**2!=d+1
        total+=1
        vs=sorted([vp(q*q-1,p) for q,_ in fac(D)],reverse=True)
        assert p**sum(vs)<D
        k=sum(v>0 for v in vs)
        if not k:continue
        coupled+=1
        assert D>p+1
        if k==1:one+=1
        else:multi+=1
        if L<=2*D-3:balanced+=1
        for sign in [-1,1]:
            for m in divs(p+sign):
                if m<3 or m%2==0:continue
                assert m<D
                r=L%m
                assert r in [1,m-1]
                M=(L-1)//m+1 if r==1 else (L+1)//m
                if M*(D+L)==D*L+1:
                    if r==1:
                        plus_eq+=1
                        assert (m*m*M*M)%(D*L+1)!=0
                    else:
                        minus_eq+=1
                        assert m==D
                if L<=2*D-3:
                    assert (m-1)*D-m>=L
print("dominant pairs",total,"coupled",coupled,"one coupled prime",one,"multiple",multi,"balanced",balanced,"saturation candidates",plus_eq,minus_eq)
print("PASS; necessary arithmetic and matrix checks only.")
