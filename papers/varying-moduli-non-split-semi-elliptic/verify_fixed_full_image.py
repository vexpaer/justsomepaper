#!/usr/bin/env python3
"""Finite exact checks for full-image primitive tails, including p=2."""
from fractions import Fraction as F
from collections import Counter
from math import gcd

def vp(x,p):
    if x==0:return 9999
    a=0
    while x%p==0:a+=1;x//=p
    return a

def sawtooth(n):
    # Verify (1-X) S(X) = -(1+X)/2 modulo 1+X+...+X^(p-1),
    # which gives the Fourier value for every nonzero frequency at prime p.
    a=[F(0)]+[F(h,n)-F(1,2) for h in range(1,n)]
    b=[a[j]-a[(j-1)%n]+(F(1,2) if j in (0,1) else 0) for j in range(n)]
    assert len(set(b))==1
    assert sum(a)==0

def char_conditions(p,a):
    q=p**a
    if p==2:
        # generators -1 and 5; conductors by their explicit additive phases
        N=2**(a-2) if a>=2 else 1
        U={(-1)**e*pow(5,j,q)%q:(e,j) for e in range(2) for j in range(N)}
        assert len(U)==q//2
        phase=lambda r,j: ((U[r][0]*N//2 + U[r][1]*j)%N) if N%2==0 else U[r][0]
        ks=range(N)
    else:
        size=q-q//p
        g=next(g for g in range(1,q) if gcd(g,q)==1 and len({pow(g,j,q) for j in range(size)})==size)
        U={pow(g,i,q):i for i in range(size)}
        phase=lambda r,j:(U[r]*j)%size
        ks=range(1,size,2)
    count=0
    for j in ks:
        def stable(k):
            return all(phase(u,j)==0 for u in U if (u-1)%p**k==0)
        b=next(k for k in range(1,a+1) if stable(k))
        assert b>=2 if p==2 else b>=1
        # Every ratio in the Mackey intersection occurs with u=1.
        for k in range(1,a):
            ratios={1+p**k*z for z in range(p**(a-k))}
            assert ratios=={u for u in U if (u-1)%p**k==0}
            assert stable(k)==(k>=b)
            count+=len(ratios)
        assert 1+sum(stable(k) for k in range(1,a))==a-b+1
    return count

def signed(n,v):
    u=(v[0]%n,v[1]%n)
    return min(u,((-u[0])%n,(-u[1])%n))

def fibers(p,a):
    q=p**a
    r=q//p
    items={signed(q,(x,y)) for x in range(q) for y in range(q)
           if x%p or y%p}
    rows=Counter(signed(r,(x,y)) for x,y in items)
    assert set(rows.values())=={p*p}
    assert len(items)-len(rows)==(p*p-1)**2*p**(2*a-4)//2
    # Explicit final-kernel translations move any first lift through all p² children.
    for x,y in list(items)[:256]:
        if x%p:
            k=pow(x,-1,p); d=(k,0)
        else:
            k=pow(y,-1,p); d=(0,k)
        assert (x*d[0]+y*d[1])%p==1
        orb={signed(q,(x+r*i,y+r*j)) for i in range(p) for j in range(p)}
        assert len(orb)==p*p and {signed(r,v) for v in orb}=={signed(r,(x,y))}
    return len(items)

total=chars=0
for p in (2,3,5,7,11,13,17,19,23,29,31):
    if p>2:sawtooth(p)
    for a in range(2,9):
        if p**a<=256:chars+=char_conditions(p,a)
        if a>=3 and p**a<=160:total+=fibers(p,a)
print(f"PASS exact sawtooth over 10 odd primes, {chars} Mackey ratios, {total} signed lifts.")
