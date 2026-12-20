"""Exact replay of the sharp distinct-ray threshold in the Fano cone."""
import json
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

from verify_fano_small_vertex_grams import A, COS2, D, EDGES, V, compatible, psd


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    return x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def sum_q2(values):
    answer = (0, 0)
    for value in values:
        answer = add(answer, value)
    return answer


def nonnegative(x):
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    return a * a >= 2 * b * b if a > 0 else 2 * b * b >= a * a


def matrix_mul(left, right):
    return [[sum_q2(mul(x, y) for x, y in zip(row, col))
             for col in zip(*right)] for row in left]


def verify_quadratic_certificate(a):
    group = [g for g in A if {g[i] for i in a} == set(a)]
    pending = set(combinations(range(12), 2))
    orbits = []
    while pending:
        i, j = min(pending)
        orbit = {tuple(sorted((a.index(g[a[i]]), a.index(g[a[j]])))) for g in group}
        assert orbit <= pending
        pending -= orbit
        orbits.append(orbit)
    # M is four times the unit-diagonal Gram, represented by a+b*sqrt(2).
    entries = [(4, -3), (-2, 0), (-10, 6), (2, 0), (-1, 0),
               (16, -12), (100, -72), (2, 0), (-70, 48)]
    assert len(entries) == len(orbits)
    M = [[(4, 0) if i == j else (0, 0) for j in range(12)] for i in range(12)]
    for (x, y), orbit in zip(entries, orbits):
        for i, j in orbit:
            M[i][j] = M[j][i] = (x, y)
            assert nonnegative((x - 2 * COS2[D[a[i]][a[j]]], y))
    assert all(sum_q2(row) == (0, 0) for row in M)
    # A real symmetric matrix annihilated by a polynomial with only
    # nonnegative roots is positive semidefinite.
    R = M
    for e, f in [(276, -192), (78, -48), (-192, 144)]:
        assert nonnegative((e, f))
        A0 = [row.copy() for row in M]
        for i in range(12):
            A0[i][i] = add(A0[i][i], (-e, -f))
        R = matrix_mul(R, A0)
    assert all(x == (0, 0) for row in R for x in row)


def main():
    records = json.loads(Path(__file__).with_name("fano_distinct_vertex_grams.json").read_text())
    covered = set()
    for a0, q, M in records:
        a = tuple(a0)
        k = len(a)
        assert tuple(sorted(set(a))) == a and a not in covered
        assert 10 <= k <= 13 and all(i in V for i in a)
        assert type(q) is int and q > 0 and len(M) == k and all(len(row) == k for row in M)
        assert all(type(x) is int for row in M for x in row)
        assert all(M[i][i] == q and sum(M[i]) == 0 for i in range(k))
        assert all(M[i][j] == M[j][i] and 2*M[i][j] >= q*COS2[D[a[i]][a[j]]]
                   for i, j in combinations(range(k), 2))
        assert psd(M)
        covered.add(a)
    exceptional = (0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13)
    assert exceptional not in covered
    verify_quadratic_certificate(exceptional)
    covered.add(exceptional)
    used = set()
    counts = Counter()
    for k in range(10, 14):
        seen = set()
        for a in combinations(V, k):
            if a in seen:
                continue
            orbit = {tuple(sorted(g[i] for i in a)) for g in A}
            assert a == min(orbit) and orbit.isdisjoint(seen)
            assert compatible(a, k) and a in covered
            seen.update(orbit)
            used.add(a)
            counts[k] += 1
        assert len(seen) == comb(14, k)
    assert used == covered and counts == {10: 12, 11: 5, 12: 3, 13: 1}
    assert compatible(V, 14)
    N = [[int((i, j) in EDGES) for j in range(7, 14)] for i in range(7)]
    assert len(EDGES) == 21 and all(sum(row) == 3 for row in N)
    assert all(sum(col) == 3 for col in zip(*N))
    assert all(sum(x*y for x, y in zip(N[i], N[j])) == 1 + 2*(i == j)
               for i in range(7) for j in range(7))
    assert 21**2 > 4 * 7**2 * 2
    print("21 feasible incidence orbits:", dict(counts))
    print("Full 14-ray support: exact incidence obstruction.")


if __name__ == "__main__":
    main()
