#!/usr/bin/env python3
"""Exact independent audit of the q=10, negative-degree <=3 obstruction."""
from math import comb
from itertools import product
from random import Random

Q = 10
weights = {4: 5, 5: 15, 6: 29, 7: 46, 8: 65, 9: 85, 10: 105}


def invert(a):
    return [sum((-1)**(t-j)*comb(Q-j,t-j)*a[j]
                for j in range(t+1)) for t in range(Q+1)]


def forward(h):
    return [sum(comb(Q-t,j-t)*h[t] for t in range(j+1))
            for j in range(Q+1)]


# Coefficient-level certificate, no LP solver involved.
actual = [
    sum(w*(-1)**(t-j)*comb(Q-j,t-j) for t,w in weights.items() if t>=j)
    for j in range(Q+1)
]
wanted = [20,0,-1,0,0,0,0,1,0,-20,105]
assert actual == wanted, actual

# Check complete high-support profiles allowed by the budget and necessary
# existence of two distinct monomial supports whose union is [10].
# In the reduced Boolean ring the full-support coefficient must be two.
triples = []
for u,v,w in product(range(8),range(3),range(2)):
    if 5*u+15*v+29*w >35:
        continue
    possible_pair = (v>=2 or u*w>=1 or v*w>=1 or w>=2)
    if possible_pair:
        triples.append((u,v,w))
assert triples == [(0,2,0),(1,0,1),(1,2,0)], triples

# Exhaustive independent check over all a1,a2,a3 within the simple bounds,
# including layer vectors that violate the stronger case-specific bounds.
# The proof's algebra eliminates them without enumeration.
tested=0
for u,v,w in triples:
    for a,b,c in product(range(11),range(6),range(121)):
        low = [1,a,b,c]
        h = [sum((-1)**(t-j)*comb(Q-j,t-j)*low[j]
                 for j in range(t+1)) for t in range(4)]
        h += [u,v,w,0,0,0,1]
        a_all = forward(h)
        tested+=1
        assert a_all[:4] == low
        assert invert(a_all)==h
        feasible=(a_all[9]==0 and a_all[10]==0 and
                  all(0 <= value <= comb(Q,j) for j,value in enumerate(a_all)))
        assert not feasible, (u,v,w,low,a_all)
# Explicit candidate from the unique congruence case.
assert forward([1,-7,22,-19,0,2,0,0,0,0,1])[6]==213>comb(Q,6)
assert tested == 23958

# Independent full Boolean-lattice inversion cross-check: a random function's
# individual coefficients are calculated using the subset Möbius transform.
rng=Random(20261225)
for _ in range(100):
    f=[rng.randrange(2) for i in range(1<<Q)]
    f[-1]=0
    c=f[:]
    for i in range(Q):
        for m in range(1<<Q):
            if m>>i&1:
                c[m]-=c[m^(1<<i)]
    A=[0]*(Q+1);H=[0]*(Q+1)
    for m in range(1<<Q):
        A[m.bit_count()]+=f[m]
        H[m.bit_count()]+=c[m]
    assert invert(A)==H and forward(H)==A
    assert sum(weights[t]*H[t] for t in weights)==20*A[0]-A[2]+A[7]-20*A[9]
print(f"PASS: exact dual coefficients; {len(triples)} high profiles; {tested:,} integer initial count vectors; 100 full-cube transform checks")
