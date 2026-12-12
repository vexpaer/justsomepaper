#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the complete resolution of:
- Conjecture [1091] (Figueroa-Centeno, Ichishima & Muntaner-Batle 2002; Gallian 2026 §5.2 p. 174):
    K_{1,m} U K_{1,n} is super edge-magic iff (n+1) | m or (m+1) | n.
- Conjecture [1092] (Figueroa-Centeno, Ichishima & Muntaner-Batle 2006; Gallian 2026 §5.2 p. 181):
    mu_s(2 K_{1,n}) = 1 for all n >= 1.
"""

import sys


def verify_sem_total(num_verts, edges, f_verts, f_edges):
    """Verify full super edge-magic total labeling definition."""
    q = len(edges)
    assert len(f_verts) == num_verts
    assert len(f_edges) == q
    assert sorted(f_verts) == list(range(1, num_verts + 1)), "Vertex labels != {1..V}"
    assert sorted(f_edges) == list(range(num_verts + 1, num_verts + q + 1)), "Edge labels != {V+1..V+E}"
    sums = [f_verts[u] + f_verts[v] + f_edges[idx] for idx, (u, v) in enumerate(edges)]
    assert len(set(sums)) == 1, f"Non-constant magic sums: {sums}"
    return True


def verify_sem_two_stars(m, n, c1, l1, c2, l2):
    """Verify super edge-magic labeling of K_{1,m} U K_{1,n}."""
    V = m + n + 2
    E = m + n
    assert len(l1) == m and len(l2) == n
    f_verts = [c1] + list(l1) + [c2] + list(l2)
    edges = [(0, 1 + i) for i in range(m)] + [(1 + m, 2 + m + j) for j in range(n)]
    edge_sums = [f_verts[u] + f_verts[v] for (u, v) in edges]
    s_min = min(edge_sums)
    assert sorted(edge_sums) == list(range(s_min, s_min + E))
    sigma = V + E + s_min
    f_edges = [sigma - es for es in edge_sums]
    return verify_sem_total(V, edges, f_verts, f_edges)


def construct_two_stars_multiple(n, k):
    """Explicit construction for m = k * (n + 1), k >= 1, n >= 1."""
    m = k * (n + 1)
    d = k + 1
    V = m + n + 2  # = 1 + (n + 1) * d
    c2 = 1
    c1 = 1 + d
    l2 = [1 + i * d for i in range(2, n + 2)]
    l2_set = set(l2)
    l1 = [x for x in range(1, V + 1) if x != c2 and x != c1 and x not in l2_set]
    return m, c1, l1, c2, l2


def construct_2k1n_plus_k1(n):
    """Explicit 1-line super edge-magic labeling of 2 K_{1,n} U K_1 for all n >= 1."""
    V = 2 * n + 3
    E = 2 * n
    c1 = 1
    l1 = list(range(n + 4, 2 * n + 4))
    c2 = 2
    l2 = list(range(3, n + 3))
    iso = n + 3
    f_verts = [c1] + l1 + [c2] + l2 + [iso]
    edges = [(0, 1 + i) for i in range(n)] + [(1 + n, 2 + n + j) for j in range(n)]
    edge_sums = [f_verts[u] + f_verts[v] for (u, v) in edges]
    s_min = min(edge_sums)
    assert sorted(edge_sums) == list(range(s_min, s_min + E))
    sigma = V + E + s_min
    f_edges = [sigma - es for es in edge_sums]
    return verify_sem_total(V, edges, f_verts, f_edges)


def exhaustive_sem_two_stars(m, n):
    """Exact backtracking search for super edge-magic labeling of K_{1,m} U K_{1,n}."""
    V = m + n + 2
    E = m + n
    for c1 in range(1, V + 1):
        for c2 in range(1, V + 1):
            if c1 == c2:
                continue
            rem = [x for x in range(1, V + 1) if x != c1 and x != c2]
            # Choose L2 of size n from rem
            from itertools import combinations
            for l2 in combinations(rem, n):
                l2_set = set(l2)
                l1 = [x for x in rem if x not in l2_set]
                sums = [c1 + x for x in l1] + [c2 + y for y in l2]
                if len(set(sums)) == E and max(sums) - min(sums) == E - 1:
                    return True
    return False


def main():
    # 1. Explicit construction for m = k * (n + 1), 1 <= n <= 30, 1 <= k <= 15
    cnt = 0
    for n in range(1, 31):
        for k in range(1, 16):
            m, c1, l1, c2, l2 = construct_two_stars_multiple(n, k)
            verify_sem_two_stars(m, n, c1, l1, c2, l2)
            cnt += 1
    print(f"[1/3] Explicit K_{{1,k(n+1)}} U K_{{1,n}} construction verified for {cnt} pairs (1<=n<=30, 1<=k<=15).")

    # 2. Explicit construction for 2 K_{1,n} U K_1 for 1 <= n <= 100
    for n in range(1, 101):
        construct_2k1n_plus_k1(n)
    print("[2/3] Explicit 2 K_{1,n} U K_1 construction verified for all 1 <= n <= 100.")

    # 3. Exhaustive backtracking iff check for 1 <= m, n <= 6
    checked = 0
    for m in range(1, 7):
        for n in range(1, 7):
            expected = (m % (n + 1) == 0) or (n % (m + 1) == 0)
            actual = exhaustive_sem_two_stars(m, n)
            assert actual == expected, f"Mismatch at ({m},{n}): expected {expected}, got {actual}"
            checked += 1
    print(f"[3/3] Exhaustive backtracking confirmed iff characterization on all {checked} pairs (1<=m,n<=6).")
    print("ALL_PASS")


if __name__ == "__main__":
    main()
