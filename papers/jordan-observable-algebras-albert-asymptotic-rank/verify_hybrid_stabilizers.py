#!/usr/bin/env python3
"""Exact arithmetic audit for the hybrid-product stabilizer and antichain section."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def sign(seq):
    return (-1) ** sum(x > y for i, x in enumerate(seq) for y in seq[i+1:])


def determinant(A):
    return sum(sign(s) * prod(A[i*3 + s[i]] for i in range(3))
               for s in permutations(range(3)))


def polarized_unit_det(xs):
    result = 0
    for bits in product((0, 1), repeat=3):
        A = [0] * 9
        for use, index in zip(bits, xs):
            A[index] += use
        result += (-1) ** (3-sum(bits)) * determinant(A)
    return result


volume = {x: sign(x) for x in permutations(range(3))}
determinant_checks = 0
for xs in product(range(9), repeat=3):
    assert polarized_unit_det(xs) == (
        volume.get(tuple(x//3 for x in xs), 0) *
        volume.get(tuple(x%3 for x in xs), 0)
    )
    determinant_checks += 1

pairs = list(combinations(range(6), 2))
pfaffian = {}
for xs in product(range(15), repeat=3):
    term = tuple(y for x in xs for y in pairs[x])
    if len(set(term)) == 6:
        pfaffian[xs] = sign(term)
assert len(pfaffian) == 90 and len(volume) == 6
assert all(pfaffian[k] == pfaffian[k[1], k[0], k[2]] for k in pfaffian)


def mod_rank(rows, p):
    pivots = {}
    for initial in rows:
        row = {k: v % p for k, v in initial.items() if v % p}
        while row:
            pivot = min(row)
            if pivot not in pivots:
                inv = pow(row[pivot], -1, p)
                pivots[pivot] = {k: v*inv % p for k, v in row.items()}
                break
            c = row[pivot]
            for k, v in pivots[pivot].items():
                r = (row.get(k, 0) - c*v) % p
                if r:
                    row[k] = r
                else:
                    row.pop(k, None)
    return len(pivots)


def action_matrix(n, tensor, mode):
    rows = {}
    for x, value in tensor.items():
        for leg in range(3):
            if mode == 'centroid' and leg == 2:
                continue
            for j in range(n):
                y = list(x)
                y[leg] = j
                k = x[leg]*n + j
                if mode == 'independent':
                    k += leg*n*n
                row = rows.setdefault(tuple(y), {})
                row[k] = row.get(k, 0) + (-value if mode == 'centroid' and leg == 1 else value)
    return list(rows.values())


checks = 0
for n, tensor, common in ((3, volume, 8), (15, pfaffian, 35)):
    for p in (101, 1009):
        for mode, nullity in (('common', common), ('independent', common+2), ('centroid', 1)):
            columns = (3 if mode == 'independent' else 1)*n*n
            assert columns - mod_rank(action_matrix(n, tensor, mode), p) == nullity
            checks += 1

assert F(11, 10)**6 < 2
assert F(2986649, 100000) > 27*F(11, 10)
antichain_checks = 0
for k in range(1, 49):
    signatures = set()
    for j in range(k+1):
        a, b = 2*j, 6*(k-j)
        assert 27**a * 3**b == 729**k
        assert 5*max(2*j, 3*(k-j)) >= 6*k
        signatures.add((a, b))
        antichain_checks += 1
    assert len(signatures) == k+1
print(f'{determinant_checks} exact determinant coefficients; {checks} modular Lie/centroid nullities; '
      f'{antichain_checks} integer antichain format and exponent checks')

# Here overlaps are computed with independent operators in all legs, including W's nilpotent centroid.
def centroid_matrix(n, tensor):
    rows = {}
    for x, value in tensor.items():
        for leg in range(3):
            for j in range(n):
                y = list(x)
                y[leg] = j
                col = leg*n*n+x[leg]*n+j
                for block in ((0, 1) if leg == 0 else (leg-1,)):
                    row = rows.setdefault((block, *y), {})
                    row[col] = row.get(col, 0) + (value if leg == 0 else -value)
    return list(rows.values())


ghz = {(0, 0, 0): 1, (1, 1, 1): 1}
w = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
cat_checks = 0
for C, expected in ((ghz, 4), (w, 5)):
    P = {tuple(2*a+b for a,b in zip(x,y)): v*u
         for x,v in volume.items() for y,u in C.items()}
    for prime in (101, 1009):
        hc = 12-mod_rank(action_matrix(2,C,'independent'),prime)
        dt = 12-mod_rank(centroid_matrix(2,C),prime)
        hp = 108-mod_rank(action_matrix(6,P,'independent'),prime)
        dp = 108-mod_rank(centroid_matrix(6,P),prime)
        assert (hc,dt,hp,dp) == (expected,2,expected+16,2), (hc,dt,hp,dp)
        cat_checks += 4
assert set(w) == {(1,0,0),(0,1,0),(0,0,1)}
print(f'{cat_checks} concrete catalyst nullities, including nonscalar semisimple and nilpotent centroid examples')

# Exact shifted-marginal audit for the genuinely unstable W catalyst.
# W + c*000 has W as its first-weight part. This tests the weighted
# character normalization; the orbit-closure step is proved in the article.
def marginal(tensor, dim, leg):
    fibers = {}
    for x, factor in tensor.items():
        residual = x[:leg] + x[leg+1:]
        fibers.setdefault(residual, [0]*dim)[x[leg]] = factor
    norm = sum(x*x for x in tensor.values())
    return [[F(sum(v[i]*v[j] for v in fibers.values()), norm) for j in range(dim)]
            for i in range(dim)]


shift_checks = 0
for c in (-7, -1, 0, 1, 5):
    unstable = dict(w)
    if c:
        unstable[(0,0,0)] = c
    assert min(sum(1-2*b for b in x) for x in unstable) == 1
    assert {x:v for x,v in unstable.items() if sum(1-2*b for b in x) == 1} == w
for q in range(1, 4):
    base, d = {(0,0,0): 1}, 1
    for _ in range(q):
        base = {tuple(3*a+b for a,b in zip(x,y)): u*v
                for x,u in base.items() for y,v in volume.items()}
        d *= 3
    z = {tuple(2*a+b for a,b in zip(x,y)): u*v
         for x,u in base.items() for y,v in w.items()}
    norm_squared = 6*d
    for leg in range(3):
        m = marginal(z, 2*d, leg)
        for i,j in product(range(2*d), repeat=2):
            expected = (F(1,2*d) + F(1-2*(i%2),norm_squared)) if i==j else F(0)
            assert m[i][j] == expected
            shift_checks += 1
print(f'{shift_checks} exact shifted marginal entries for nonpolystable W catalysts')
