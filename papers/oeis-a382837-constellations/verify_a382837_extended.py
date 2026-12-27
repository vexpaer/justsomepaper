#!/usr/bin/env python3
"""Independent OEIS A382837 replay and certified lower-natural-density bound.
Supply an unaltered b382837.txt from https://oeis.org/A382837/b382837.txt.
No external packages. The finite certificate is not a proof of density existence.
"""
import sys, math
from fractions import Fraction as F
from itertools import product

def replay(filename):
    rows = [tuple(map(int,line.split())) for line in open(filename) if line.strip() and not line.startswith('#')]
    assert [i for i,_ in rows] == list(range(1,len(rows)+1))
    expected = [x for _,x in rows]
    N = expected[-1]
    # Sieve ascending cofactor d. Reciprocals are exactly descending divisors n/d.
    phi = list(range(N+1))
    alt = [0]*(N+1)
    parity = bytearray(N+1)
    for d in range(1,N+1):
        if d>1 and phi[d]==d:
            for n in range(d,N+1,d): phi[n] -= phi[n]//d
        for n in range(d,N+1,d):
            alt[n] += (-1 if parity[n] else 1)*(n//d)
            parity[n] ^= 1
    actual = [n for n in range(1,N+1) if n-alt[n]>phi[n]]
    assert expected==actual
    print(f"PASS all {len(actual)} published terms, exact exhaustive range 1..{N}; odd terms {sum(n%2 for n in actual)}")
    # Check the sharp odd and general minimum-prime inequalities independently.
    spf=[0]*(N+1)
    for p in range(2,N+1):
        if not spf[p]:
            for n in range(p,N+1,p):
                if not spf[n]: spf[n]=p
    for n in range(2,N+1):
        p=spf[n]
        assert p*(p+1)*(n-alt[n])>=n
        if n%6==3: assert 15*(n-alt[n])>=2*n
    print(f"PASS {N-1} minimum-prime bounds and {(N+3)//6} sharpened odd bounds")

def density(B):
    # Partition integers by all prime valuations truncated at p^e <= B.
    primes=[p for p in range(2,B+1) if all(p%d for d in range(2,math.isqrt(p)+1))]
    caps=[max(e for e in range(1,B+1) if p**e<=B) for p in primes]
    # The classes depend only on n mod L; a single class has exact density
    # prod [(p-1)/p^(e+1) for e<cap, or 1/p^cap].
    L=math.prod(p**e for p,e in zip(primes,caps))
    # Work with integer numerators and a common denominator L.
    options=[[(e, (p-1)*p**(cap-e-1) if e<cap else 1) for e in range(cap+1)] for p,cap in zip(primes,caps)]
    divides=[]
    for d in range(2,B+1):
        x=d; es=[]
        for i,p in enumerate(primes):
            if x%p: continue
            e=0
            while x%p==0: x//=p; e+=1
            es.append((i,e))
        assert x==1
        divides.append((d,es))
    common=math.lcm(*range(1,B+2)); certified=odd=total=0; count=classes=0
    for vals in product(*options):
        es=[e for e,_ in vals]; weight=math.prod(w for _,w in vals)
        total+=weight; classes+=1
        # (n-chi(n))/n = 1/d2 - 1/d3 + 1/d4 - ...
        coeff=0; sign=1
        for d,req in divides:
            if all(es[i]>=e for i,e in req):
                coeff += sign*(common//d); sign=-sign
        # A positive last term can be cancelled only by <=1/(B+1).
        if sign==-1: coeff -= common//(B+1)
        # Alternatively zero is always a lower bound.
        coeff=max(coeff,0)
        pn=math.prod(p-1 for p,e in zip(primes,es) if e)
        pd=math.prod(p for p,e in zip(primes,es) if e)
        if coeff*pd>common*pn:
            certified+=weight; count+=1
            if es[0]==0: odd+=weight
    assert total==L
    exact=F(certified,L); exactodd=F(odd,L)
    print(f"B={B} classes={classes} certified={count} density >= {exact} = {float(exact):.12f}; odd >= {exactodd} = {float(exactodd):.12f}")
    return exact,exactodd

if __name__=='__main__':
    replay(sys.argv[1])
    for B in (15,23,31,37,41,43,47,53):
        bound, odd = density(B)
    assert bound == F(920935350625927485,15208273956022020874)
