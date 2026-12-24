#!/usr/bin/env python3
"""Exact controls for marginal XOR-convolution domination and all integer moments.
Pure Python standard library; all arithmetic is Gaussian or ordinary integers."""
from itertools import product
from random import Random
rng=Random(202612240848)
Z=(0,0); ONE=(1,0); I=(0,1)
IPOW=(ONE,I,(-1,0),(0,-1))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cj(a):return a[0],-a[1]
def scale(a,s):return a[0]*s,a[1]*s
def sq(a):return a[0]**2+a[1]**2
def parity(a,b):return -1 if (a&b).bit_count()%2 else 1
def conv(a,b):
    n=len(a)
    out=[Z]*n
    for x in range(n):
        if a[x]==Z:continue
        for y in range(n):
            if b[y]!=Z:out[x^y]=add(out[x^y],mul(a[x],b[y]))
    return out
def conv_real(a,b):
    n=len(a);out=[0]*n
    for x in range(n):
        if a[x]==0:continue
        for y in range(n):
            if b[y]:out[x^y]+=a[x]*b[y]
    return out
def moment_pauli(f,n,m):
    d=1<<n; t=0;t2=0
    for a,b in product(range(d),repeat=2):
        h=Z
        for x,v in enumerate(f):
            h=add(h,scale(mul(cj(f[x^a]),v),parity(x,b)))
        h=mul(h,IPOW[(a&b).bit_count()%4])
        assert h[1]==0
        t+=h[0]**(2*m);t2+=h[0]**2
    n2=sum(sq(v) for v in f)
    assert t2==d*n2*n2 and t%d==0 and t<=d*n2**(2*m)
    return t//d
def moment_conv(f,m):
    n=len(f);out=0
    for a in range(n):
        h=[mul(cj(f[x^a]),f[x]) for x in range(n)]
        c=[ONE]+[Z]*(n-1)
        for j in range(m):c=conv(c,h)
        out+=sum(sq(v) for v in c)
    return out
def T(f,m):
    n=len(f);out=0
    for a in range(n):
        h=[f[x]*f[x^a] for x in range(n)]
        c=[1]+[0]*(n-1)
        for j in range(m):c=conv_real(c,h)
        out+=sum(v*v for v in c)
    return out
def pol(f,e):
    a=list(f);bit=1<<(e.bit_length()-1)
    for x in range(len(a)):
        if x&bit==0:
            y=x^e
            if a[x]<a[y]:a[x],a[y]=a[y],a[x]
    return a

# Exact independent Pauli and XOR moment comparison for complex Gaussian
# integer amplitudes, orders 1 through 7.
cnt=0
for n in (1,2,3):
    for _ in range(12):
        f=[(rng.randrange(-3,4),rng.randrange(-3,4)) for x in range(1<<n)]
        for m in range(1,8):
            assert moment_pauli(f,n,m)==moment_conv(f,m)
            cnt+=1
print("Gaussian integer Pauli/convolution exact comparisons:",cnt)

# Check general mixed inequality directly by XOR convolution and square
# both sides; no roots or approximations.
cnt=0
for n in (1,2,3):
    d=1<<n
    for q in range(2,13):
        for _ in range(12):
            p=[[rng.randrange(0,5) for _ in range(d)] for i in range(q)]
            r=[[rng.randrange(0,5) for _ in range(d)] for i in range(q)]
            total=0;rhs=1
            for t in range(d):
                z=[1]+[0]*(d-1)
                for i in range(q):
                    z=conv_real(z,[p[i][y]*r[i][y^t] for y in range(d)])
                total+=z[0]
            for i in range(q):
                rhs*=sum(x*x for x in p[i])*sum(x*x for x in r[i])
            assert total**2<=rhs
            cnt+=1
print("General mixed convolution checks:",cnt)

# Integer-order polarization, plus full sort through all inversions.
cnt=steps=0
for n in (1,2,3):
    for _ in range(15):
        f=[rng.randrange(6) for x in range(1<<n)]
        for m in range(2,8):
            u=T(f,m)
            for e in range(1,1<<n):
                assert T(pol(f,e),m)>=u
                cnt+=1
        g=f[:]
        while True:
            inv=next(((x,y) for x,y in product(range(len(g)),repeat=2) if x<y and g[x]<g[y]),None)
            if inv is None:break
            z=pol(g,inv[0]^inv[1])
            assert sum(i*v for i,v in enumerate(z))<sum(i*v for i,v in enumerate(g))
            assert T(z,5)>=T(g,5)
            g=z;steps+=1
        assert g==sorted(f,reverse=True)
print("Integer-order polarization checks:",cnt,"sorting steps:",steps)

# Equality checks for distinct spectra against exactly affine vs nonaffine
# sampled permutations. At every order 2..7.
cnt=eq=0;n=3;d=1<<n
f=list(range(d-1,-1,-1))
best={m:T(f,m) for m in range(2,8)}
for _ in range(100):
    p=rng.sample(range(d),d)
    affine=all(p[x^y]==p[x]^p[y]^p[0] for x,y in product(range(d),repeat=2))
    g=[f[p[x]] for x in range(d)]
    for m in range(2,8):
        v=T(g,m)
        assert v<=best[m] and (v==best[m])==affine
        eq+=affine;cnt+=1
for _ in range(40):
    p=list(range(d))
    for k in range(5):
        bit1,bit2=rng.sample(range(n),2); shift=rng.randrange(d)
        p=[x^((1<<bit1) if x&(1<<bit2) else 0)^shift for x in p]
    assert len(set(p))==d
    assert all(p[x^y]==p[x]^p[y]^p[0] for x,y in product(range(d),repeat=2))
    g=[f[p[x]] for x in range(d)]
    for m in range(2,8):
        assert T(g,m)==best[m]
        eq+=1;cnt+=1
print("Distinct-spectrum equality controls:",cnt,"affine equalities:",eq)

# Dense arbitrary complex rational unitaries on B; exact integer scale.
def makeV(d):
    V=[[ONE if i==j else Z for j in range(d)] for i in range(d)];L=1
    for _ in range(4):
        u,v=rng.sample(range(d),2);U=V[u][:];W=V[v][:]
        for i in range(d):
            if i not in (u,v):V[i]=[scale(a,5) for a in V[i]]
        if rng.randrange(2):
            V[u]=[add(scale(a,3),scale(b,4)) for a,b in zip(U,W)]
            V[v]=[add(scale(a,-4),scale(b,3)) for a,b in zip(U,W)]
        else:
            V[u]=[add(scale(a,3),mul((0,4),b)) for a,b in zip(U,W)]
            V[v]=[add(mul((0,4),a),scale(b,3)) for a,b in zip(U,W)]
        L*=5
    for a,b in product(range(d),repeat=2):
        z=Z
        for row in V:z=add(z,mul(cj(row[a]),row[b]))
        assert z==(L*L if a==b else 0,0)
    return V,L
cnt=strict=0
for na,nb in ((1,3),(2,2),(2,3),(3,2),(3,3)):
    da,db=1<<na,1<<nb
    for _ in range(10):
        r=rng.randrange(1,min(da,db)+1)
        mu=sorted((rng.randrange(1,8) for i in range(r)),reverse=True)
        A=rng.sample(range(da),r);idx=rng.sample(range(db),r)
        V,L=makeV(db);f=[Z]*(da*db);row=[0]*da
        for i,x in enumerate(A):
            eta=rng.choice(IPOW);row[x]=L*mu[i]
            for y in range(db):f[x*db+y]=scale(mul(eta,V[y][idx[i]]),mu[i])
        assert all(sum(sq(f[x*db+y]) for y in range(db))==row[x]**2 for x in range(da))
        # CB moment is exactly T of its padded one-side row norms.
        cb=[Z]*(da*db)
        for i,u in enumerate(mu):cb[i*db+i]=(L*u,0)
        for m in (2,3,4,5):
            p=moment_pauli(f,na+nb,m)
            a=T(row,m);b=T(sorted(row,reverse=True),m)
            assert p<=a<=b
            assert b==moment_pauli(cb,na+nb,m)
            strict+=p<b;cnt+=1
print("Exact complex rational one-sided unitary/order checks:",cnt,"strict:",strict)
print("PASS")

