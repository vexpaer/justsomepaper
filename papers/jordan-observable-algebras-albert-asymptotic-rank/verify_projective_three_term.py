#!/usr/bin/env python3
"""Exact diagnostics for the sharp three-term incidence comparison."""
from fractions import Fraction as Q
from itertools import combinations, product


def match(q, trials):
    z = [(1, a, b) for a, b in product(range(q), repeat=2)]
    z += [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
    n = len(z)
    inc = [{j for j, l in enumerate(z)
            if sum(a*b for a, b in zip(p, l)) % q == 0} for p in z]
    for trial in range(trials):
        i = 47*trial % n
        l1, l2 = sorted(inc[i])[trial:trial+2]
        j = next(p for p in range(n) if p != i and l2 in inc[p])
        assigned = {l1: i, l2: j}

        def augment(p, seen):
            for line in inc[p]:
                if line in seen or line in (l1, l2):
                    continue
                if l1 in inc[p] and line in inc[j]:
                    continue
                seen.add(line)
                if line not in assigned or augment(assigned[line], seen):
                    assigned[line] = p
                    return True
            return False

        for p in range(n):
            if p not in (i, j):
                assert augment(p, set())
        assert len(set(assigned.values())) == n
        assert sum(l in inc[i] and l2 in inc[p]
                   for l, p in assigned.items()) == 2
        assert sum(l in inc[j] and l1 in inc[p]
                   for l, p in assigned.items()) == 0


def det(a):
    return sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3]
                       - a[1][(i+2)%3]*a[2][(i+1)%3]) for i in range(3))


for q in (11, 13, 17, 19, 23, 29, 31):
    match(q, 10)
for q in range(8, 2049):
    n, k = q*q + q + 1, q+1
    assert Q(k*k, 2*q)-1 >= 3
    assert Q(n+1, 4) > k+2
for i in range(1, 412):
    s = 1+Q(i, 1000)
    c = s*s-1
    v = [s, 1, c]  # scale by b to give unit norm
    lam = 1/(s*(1-c))
    t = lam*c
    a = [[t, 1, 0], [1, 0, t], [0, t, 0]]
    assert [sum(x*y for x, y in zip(row, v)) for row in a] == [lam*x for x in v]
    for sign in (-1, 1):
        g = [[(lam if u == w else 0)+sign*a[u][w] for w in range(3)] for u in range(3)]
        assert all(g[u][u] >= 0 for u in range(3))
        assert all(g[u][u]*g[w][w] >= g[u][w]**2 for u, w in combinations(range(3), 2))
        assert det(g) >= 0
print("70 exact forced matchings; 4,082 Hall bound checks; 822 exact PSD matrices.")
