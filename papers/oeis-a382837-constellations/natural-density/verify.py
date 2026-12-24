#!/usr/bin/env python3
"""Exact finite checks illustrating the analytic density proof; not a proof of the limit."""
from fractions import Fraction as Q
from math import gcd, lcm, isqrt
from random import Random

def divisors(n):
    a,b=[],[]
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            a.append(i)
            if i*i!=n:b.append(n//i)
    return a+b[::-1]
def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
def S(ds,B=None):
    return sum((Q((-1)**j,d) for j,d in enumerate(ds[1:]) if B is None or d<=B),Q(0))
def phi(n):
    z=Q(1);r=n;p=2
    while p*p<=r:
        if r%p==0:
            z*=1-Q(1,p)
            while r%p==0:r//=p
        p+=1
    if r>1:z*=1-Q(1,r)
    return z
P=primes(2500)
rng=Random(382837)
ins=tr=0
for _ in range(10000):
    n=rng.randrange(2,200000);ds=divisors(n);a=S(ds);b=phi(n)
    B=rng.randrange(2,100)
    bt=Q(1)
    for p in P:
        if p>B:break
        if n%p==0:bt*=1-Q(1,p)
    Y=sum((Q(1,p) for p in P if p>B and n%p==0),Q(0))
    # Include any prime outside the finite list via exact factorization for the check.
    r=n
    for p in P:
        while r%p==0:r//=p
    if r>1:
        assert all(r%d for d in range(2,isqrt(r)+1))
        Y+=Q(1,r)
    assert abs(a-S(ds,B))<=Q(1,B+1)
    assert 0<=bt-b<=Y
    assert abs((a-b)-(S(ds,B)-bt))<=Q(1,B+1)+Y
    tr+=1
    p=P[rng.randrange(25,len(P))]
    M=rng.randrange(2,25)
    if n%p==0 or any(p<=d<=M*p for d in ds):continue
    new=sorted(ds+[p*d for d in ds]);eps=(-1)**sum(1 for d in ds if 1<d<p)
    assert abs(p*(S(new)-a)-eps*(1-a))<=Q(3,M)
    assert phi(n*p)==b*(1-Q(1,p))
    assert abs(p*((S(new)-phi(n*p))-(a-b))-(eps*(1-a)+b))<=Q(3,M)
    ins+=1
print("exact truncation and insertion checks",tr,ins)

# Certified periodic enclosure for any fixed sign pattern. Small cutoffs are
# intentionally inefficient; the analytic proof guarantees convergence as B increases.
def bracket(B,shifts,thresholds,signs,modulus=1,residue=0):
    L=lcm(*range(1,B+1));L2=lcm(L,modulus);ps=primes(B)
    eta=Q(1,isqrt(B)+(isqrt(B)**2!=B));r=Q(1,B+1)+eta
    cls={}
    for g in divisors(L):
        pf=Q(1)
        for p in ps:
            if g%p==0:pf*=1-Q(1,p)
        v=S(divisors(g),B)-pf
        cls[g]=v
    flags=[]
    for t,pos in zip(thresholds,signs):
        flags.append({g:((v>t+r,v>t-r) if pos else (v<=t-r,v<=t+r)) for g,v in cls.items()})
    low=up=0
    for a in range(L2):
        if a%modulus!=residue:continue
        pair=[flags[i][gcd(a+h,L)] for i,h in enumerate(shifts)]
        low+=all(x[0] for x in pair);up+=all(x[1] for x in pair)
    err=len(shifts)/(B*eta)
    return max(Q(0),Q(low,L2)-err),min(Q(1),Q(up,L2)+err)
for B in [7,9,11,13,15]:
    result=bracket(B,[0],[Q(0)],[True])
    pair=bracket(B,[0,2],[Q(0),Q(0)],[True,False],2,0)
    assert result[0]<=result[1] and pair[0]<=pair[1]
    print("B",B,"density",*(str(x) for x in result),"even pattern",*(str(x) for x in pair))

