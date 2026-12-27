#!/usr/bin/env python3
"""Independent finite checks for the split-marginal circuit and tilted witness."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

P_MOD = 101


def rank(columns, row_count):
    basis = {}
    for col in columns:
        w = [col.get(i, 0) for i in range(row_count)]
        for i in range(row_count):
            a = w[i] % P_MOD
            if not a:
                continue
            if i not in basis:
                basis[i] = [(u * pow(a, -1, P_MOD)) % P_MOD for u in w]
                break
            w = [(u - a * v) % P_MOD for u, v in zip(w, basis[i])]
    return len(basis)


def fibres(caps, count):
    return [u for u in product(*(range(k+1) for k in caps)) if sum(u) == count]


def marginal_rank(caps, points, symmetric=False):
    offset = (0, caps[0]+1, caps[0]+caps[1]+2)
    if not symmetric:
        return rank([{offset[i]+u[i]: 1 for i in range(3)} for u in points], sum(caps)+3)
    shapes = {tuple(sorted(u)) for u in points}
    # First-mode marginal of the uniform law on the permutation orbit,
    # times three. This column normalization is invertible over F_101.
    return rank([Counter(u) for u in sorted(shapes)], caps[0]+1)


def test_ranks():
    arbitrary = balanced = 0
    for caps in product(range(6), repeat=3):
        for a in range(sum(caps)+1):
            pts = fibres(caps, a)
            ker = len(fibres(tuple(k-2 for k in caps), a-3))
            assert len(pts)-marginal_rank(caps, pts) == ker, (caps, a)
            arbitrary += 1
    for k in range(10):
        for a in range(3*k+1):
            pts = fibres((k,)*3, a)
            dim = len({tuple(sorted(u)) for u in pts})
            ker = len({tuple(sorted(u)) for u in fibres((k-4,)*3, a-6)})
            assert dim-marginal_rank((k,)*3, pts, symmetric=True) == ker, (k, a)
            balanced += 1
    return arbitrary, balanced


def test_gain():
    weights = {(0,0,0): 1}
    for i,j in [(0,1),(1,2),(2,0)]*2:
        step = Counter()
        for u,c in weights.items():
            for k, sign in ((i,1),(j,-1)):
                e = list(u)
                e[k] += 1
                step[tuple(e)] += c*sign
        weights = {u:c for u,c in step.items() if c}
    for i in range(3):
        for a in range(5):
            assert sum(c for u,c in weights.items() if u[i] == a) == 0
    assert all(weights[tuple(4-a for a in u)] == c for u,c in weights.items())
    orbits = Counter()
    for u,c in weights.items():
        orbits[tuple(sorted(u, reverse=True))] += c
    assert dict(orbits) == {(4,2,0):6,(4,1,1):-6,(3,3,0):-6,(3,2,1):12,(2,2,2):-6}
    # Single-child reward represented in the basis (1, log2(3), log2(5)).
    vec = [F(0)]*3
    for u,c in orbits.items():
        if min(u) == 0:
            v = {15: (0,1,1),20: (2,0,1)}[comb(6,max(u))]
        else:
            counts = Counter()
            for e in fibres(u, 3):
                counts[tuple(sorted(e))] += comb(u[0],e[0])*comb(u[1],e[1])*comb(u[2],e[2])
            assert sum(counts.values()) == 20
            v = (F(counts[(1,1,1)],10), F(counts[(0,1,2)],10), 0)
        vec = [old + 2*c*new for old,new in zip(vec,v)]
    assert vec == [-24,F(72,5),0]
    P = {u:F(comb(4,u[0])*comb(4,u[1])*comb(4,u[2]),comb(12,6)) for u in fibres((4,4,4),6)}
    assert sum(P.values()) == 1
    c = sum(z*z/P[u] for u,z in weights.items())
    assert c == 2695 and max(abs(z)/P[u] for u,z in weights.items()) == 154
    ln2_lower = sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(4))
    assert ln2_lower > F(693,1000) and 3**200 < 2**317
    eps = F(1,80000)
    gain = eps*(24-F(72,5)*F(317,200))/12 - c*eps*eps/F(693,1000)
    assert gain > F(6,10**7)
    return len(P), gain


if __name__ == '__main__':
    a,b = test_ranks()
    n,g = test_gain()
    print(f'{a} rectangular-cap ranks, {b} symmetric ranks, {n} exact labelled probabilities; certified gain >= {g} bits.')
