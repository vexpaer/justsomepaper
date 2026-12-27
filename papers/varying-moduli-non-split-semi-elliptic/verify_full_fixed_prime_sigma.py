#!/usr/bin/env python3
"""Finite replays for the full fixed-prime cyclic-tail theorem, not its transcendence proof."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

rng = Random(20261216)

def add(v, w):
    return tuple(a + b for a, b in zip(v, w))

def scale(k, v):
    return tuple(k*a for a in v)

def mat(M, v):
    a, b, c, d = M
    x, y = v
    return (a*x+b*y, c*x+d*y)

def det(v, w):
    return v[0]*w[1] - v[1]*w[0]

def line(v, p, q):
    x, y = v
    if x % p:
        return (1, (y * pow(x, -1, q)) % q)
    return ((x * pow(y, -1, q)) % q, 1)

def all_bases(p, q):
    for t in range(q):
        yield ((1,t),(0,1))
    for t in range(0,q,p):
        yield ((t,1),(-1,0))

chars = shifts = diag = grid = sums = traces = 0
for p, a in [(3,a) for a in range(2,8)] + [(5,a) for a in range(2,7)] + [(7,a) for a in range(2,6)] + [(11,3),(11,4)]:
    m, h = (a+1)//2, a//2
    B, N, Q = p**m, p**h, p**a
    stored = {}
    old = Counter()
    for w, wp in all_bases(p, B):
        assert det(w,wp) == 1
        x,y = w
        lam = (-x*y,-y*y,x*x,x*y)
        visible = line(w,p,N)
        for j in range(1,N):
            if j%p == 0:
                continue
            key = tuple(j*k%N for k in lam)
            if key not in stored:
                stored[key] = (visible,j)
            else:
                assert a%2 == 1 and stored[key] == (visible,j)
            # Nontriviality on the last congruence subgroup.
            assert any(k%p for k in key)
            old[key] += 1
            chars += 1
        for _ in range(3):
            M = tuple(rng.randrange(N) for _ in range(4))
            s = rng.randrange(N)
            z = add(w,scale(B*s,wp))
            gz = add(z,scale(B,mat(M,z)))
            exact = add(w,scale(B*((s+det(w,mat(M,w)))%N),wp))
            assert line(gz,p,Q) == line(exact,p,Q)
            shifts += 1
    assert set(old.values()) == {p if a%2 else 1}
    assert len(old) * (p if a%2 else 1) == (p*p-1)*p**(a-2)
    parent_count = Counter(line(w,p,Q//p) for w,_ in all_bases(p,Q))
    assert len(parent_count) == (p+1)*p**(a-2)
    assert set(parent_count.values()) == {p}
    assert len(parent_count)*(p-1) == (p*p-1)*p**(a-2)
    traces += len(parent_count)
    if a%2:
        for j in range(1,N):
            if j%p:
                es = set()
                for c in range(p):
                    for s in range(N):
                        t = N*c + B*s
                        dt = ((1+N)*t)%Q
                        assert dt%B == t%B
                        ds = ((dt-t)//B)%N
                        assert ds == (N//p)*c
                        es.add(j*ds%N)
                        diag += 1
                assert len(es) == p
    if Q*N <= 400000:
        for s in range(N):
            d = N//gcd(N,s)
            samples = [set() for _ in range(d)]
            for j in range(Q):
                y = (j*s%N)//(N//d)
                samples[y].add(j)
            assert samples[0] == set(range(0,Q,d))
            for row in samples:
                x = min(row)
                assert row == set(range(x,Q,d))
                grid += 1
    subtotal = sum(Fraction(1,(N//gcd(N,s))**2) for s in range(1,N))
    assert subtotal == (1-Fraction(1,N))/p < Fraction(1,p)
    sums += N-1
print(f"{chars:,} character identities; {shifts:,} translation checks; {diag:,} odd-depth diagonal checks;")
print(f"{grid:,} exact transverse residue grids; {sums:,} leading coefficient counts; {traces:,} parent-fiber counts.")
