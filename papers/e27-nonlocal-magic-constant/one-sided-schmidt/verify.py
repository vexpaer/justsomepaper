#!/usr/bin/env python3
"""Exact finite checks for the one-sided Schmidt theorem. All arithmetic is integral.
The proof in paper.tex is unbounded; these are independent regression tests."""
from itertools import product
from random import Random
from math import prod

rng=Random(20261224)
Z=(0,0)
ONE=(1,0)
I=(0,1)
IPOW=(ONE,I,(-1,0),(0,-1))
def mul(a,b): return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def cj(a): return a[0],-a[1]
def scale(a,s): return a[0]*s,a[1]*s
def sq(a): return a[0]**2+a[1]**2
def phase(a,b): return -1 if (a&b).bit_count()%2 else 1

# Independent Pauli expectation via exact basis action, never using cube formula.
def pauli_purity(f,n):
    d=1<<n
    t=0; t2=0
    for a,b in product(range(d),repeat=2):
        g=Z
        for x,v in f.items():
            w=f.get(x^a,Z)
            g=add(g,scale(mul(cj(w),v),phase(x,b)))
        g=mul(IPOW[(a&b).bit_count()%4],g)
        assert g[1]==0, ('nonhermitian',a,b,g)
        t+=g[0]**4
        t2+=g[0]**2
    l2=sum(sq(v) for v in f.values())
    assert t2==d*l2*l2 and t%d==0 and t<=d*l2**4
    return t//d

# The base, and three one-step neighbors, uniquely encode every ordered cube.
# Enumerating those four vertices over the support includes repeated vertices.
def complex_cube3(f):
    out=Z
    for x,u,v,w in product(f,repeat=4):
        a=x^u;b=x^v;c=x^w
        t=ONE
        for e in range(8):
            z=x^(a if e&1 else 0)^(b if e&2 else 0)^(c if e&4 else 0)
            if z not in f:t=Z;break
            h=f[z]
            if e.bit_count()%2:h=cj(h)
            t=mul(t,h)
        out=add(out,t)
    assert out[1]==0
    return out[0]

# Another cube implementation for all nonnegative integer arrays, recursive
# by splitting each cube in its last coordinate. No Walsh or dual-code formula.
def C(f,k):
    if k==0:return sum(f)
    return sum(C(tuple(f[x]*f[x^h] for x in range(len(f))),k-1)
               for h in range(len(f)))

def polar(f,e):
    f=list(f)
    bit=1<<(e.bit_length()-1)
    for x in range(len(f)):
        if x&bit==0:
            y=x^e
            assert x<y
            if f[x]<f[y]:f[x],f[y]=f[y],f[x]
    return tuple(f)

def sort_with_polar(f):
    f=tuple(f)
    count=0
    while True:
        pair=next(((x,y) for x,y in product(range(len(f)),repeat=2) if x<y and f[x]<f[y]),None)
        if pair is None:break
        g=polar(f,pair[0]^pair[1])
        assert sorted(g)==sorted(f)
        assert sum(i*x for i,x in enumerate(g))<sum(i*x for i,x in enumerate(f))
        assert C(g,3)>=C(f,3)
        f=g;count+=1
    return f,count

count=0
for n in (1,2,3):
    for _ in range(30):
        f={x:(rng.randrange(-3,4),rng.randrange(-3,4)) for x in range(1<<n)}
        f={x:a for x,a in f.items() if a!=Z}
        assert pauli_purity(f,n)==complex_cube3(f)
        count+=1
print("Gaussian-integer direct Pauli / cube equalities:",count)

checks=steps=0
for n in (1,2,3):
    for _ in range(30):
        f=tuple(rng.randrange(0,6) for _ in range(1<<n))
        for k in (1,2,3,4):
            val=C(f,k)
            for e in range(1,1<<n):
                assert C(polar(f,e),k)>=val
                checks+=1
        s,ct=sort_with_polar(f)
        assert s==tuple(sorted(f,reverse=True))
        steps+=ct
print("All-orders individual polarization checks:",checks,"sorting steps:",steps)

# Local monomial maps and independent phases. B labels and A labels are
# independently sampled, so the support need not be an affine graph.
checks=0
for na,nb in ((1,3),(2,2),(2,3),(3,2),(3,3)):
    for _ in range(20):
        da,db=1<<na,1<<nb
        r=rng.randrange(1,min(da,db)+1)
        mu=sorted((rng.randrange(1,8) for i in range(r)),reverse=True)
        A=rng.sample(range(da),r);B=rng.sample(range(db),r)
        f={a*db+b:scale(rng.choice(IPOW),u) for a,b,u in zip(A,B,mu)}
        cb={i*db+i:(u,0) for i,u in enumerate(mu)}
        m=pauli_purity(f,na+nb);p=pauli_purity(cb,na+nb)
        assert m==complex_cube3(f)
        assert p==complex_cube3(cb)==C(tuple(mu+[0]*(da-r)),3)
        assert m<=p
        checks+=1
print("Independent permutations and fourth-root phases:",checks)

# Dense arbitrary B-unitaries using exact rational complex Givens rotations.
# Integer matrix V and integer scale L satisfy V*V=L^2 I. Compose rotations
# with unnormalized matrix [[3,4i],[4i,3]], scaled by 5, as well as real ones
# [[3,4],[-4,3]]. Arbitrary finite products give non-monomial matrices.
def makeV(d):
    V=[[ONE if i==j else Z for j in range(d)] for i in range(d)]
    L=1
    for _ in range(4):
        u,v=rng.sample(range(d),2)
        Vu=V[u][:]; Vv=V[v][:]
        # Left multiply by an integer matrix with M*M=25I.
        for i in range(d):
            if i not in (u,v):V[i]=[scale(x,5) for x in V[i]]
        if rng.randrange(2):
            V[u]=[add(scale(a,3),scale(b,4)) for a,b in zip(Vu,Vv)]
            V[v]=[add(scale(a,-4),scale(b,3)) for a,b in zip(Vu,Vv)]
        else:
            V[u]=[add(scale(a,3),mul((0,4),b)) for a,b in zip(Vu,Vv)]
            V[v]=[add(mul((0,4),a),scale(b,3)) for a,b in zip(Vu,Vv)]
        L*=5
    for c,d2 in product(range(d),repeat=2):
        q=Z
        for row in V:q=add(q,mul(cj(row[c]),row[d2]))
        assert q==(L*L if c==d2 else 0,0)
    return V,L
checks=0;strict=0
for na,nb in ((1,3),(2,2),(2,3),(3,2),(3,3)):
    for _ in range(15):
        da,db=1<<na,1<<nb
        r=rng.randrange(1,min(da,db)+1)
        mu=sorted((rng.randrange(1,8) for i in range(r)),reverse=True)
        A=rng.sample(range(da),r); cols=rng.sample(range(db),r)
        V,L=makeV(db)
        f={}
        for i,x in enumerate(A):
            eta=rng.choice(IPOW)
            for y in range(db):
                z=scale(mul(eta,V[y][cols[i]]),mu[i])
                if z!=Z:f[x*db+y]=z
        row=[0]*da
        for i,x in enumerate(A):row[x]=L*mu[i]
        for x in range(da):
            assert sum(sq(f.get(x*db+y,Z)) for y in range(db))==row[x]**2
        p=pauli_purity(f,na+nb)
        a=C(tuple(row),3)
        cb={i*db+i:(L*u,0) for i,u in enumerate(mu)}
        b=pauli_purity(cb,na+nb)
        assert p<=a<=b
        strict+=p<b
        checks+=1
print("One-sided complex rational-unitary checks:",checks,"strict:",strict)
print("PASS")

