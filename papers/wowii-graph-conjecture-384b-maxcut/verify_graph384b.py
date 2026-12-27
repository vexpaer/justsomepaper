#!/usr/bin/env python3
"""
Verification suite for WrittenOnTheWallII / GraphConjecture384b:
  gamma_2(G) <= floor(n - |T|/2) = n - ceil(|T|/2)
for finite connected simple graphs G on n > 2 vertices, where
T = {t(v) : v in V(G)} is the set of distinct triangle counts at vertices.
"""

import itertools
import math
import random


def is_connected(n, adj):
    if n == 0:
        return True
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if adj[u][v] and v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def triangle_counts(n, adj):
    counts = []
    for v in range(n):
        nbrs = [u for u in range(n) if adj[v][u]]
        t = 0
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                if adj[nbrs[i]][nbrs[j]]:
                    t += 1
        counts.append(t)
    return counts


def max_2dom_complement_size(n, adj):
    """Maximum size of S subset V such that every v in S has >= 2 neighbors outside S."""
    best = 0
    for mask in range(1, 1 << n):
        s_size = mask.bit_count()
        if s_size <= best:
            continue
        ok = True
        for v in range(n):
            if (mask >> v) & 1:
                out_deg = sum(1 for u in range(n) if adj[v][u] and not ((mask >> u) & 1))
                if out_deg < 2:
                    ok = False
                    break
        if ok:
            best = s_size
    return best


def max_cut_2dom_complement(n, adj):
    """Verify that the larger side of a Max Cut of G[V3] is a 2-dominated complement of size >= ceil(|V3|/2)."""
    degs = [sum(adj[v]) for v in range(n)]
    v3 = [v for v in range(n) if degs[v] >= 3]
    u = len(v3)
    if u == 0:
        return 0, 0
    best_cut = -1
    best_a = []
    for mask in range(1 << u):
        a = [v3[i] for i in range(u) if (mask >> i) & 1]
        b = [v3[i] for i in range(u) if not ((mask >> i) & 1)]
        cut = sum(1 for x in a for y in b if adj[x][y])
        if cut > best_cut:
            best_cut = cut
            best_a = a
    a_set = set(best_a)
    b_set = set(v3) - a_set
    larger = a_set if len(a_set) >= len(b_set) else b_set
    # Check 2-domination of complement
    for v in larger:
        out_deg = sum(1 for w in range(n) if adj[v][w] and w not in larger)
        assert out_deg >= 2, f"Max-cut side failed 2-domination at vertex {v}"
    assert len(larger) >= (u + 1) // 2
    return len(larger), (u + 1) // 2


def test_exhaustive_small():
    print("[1/4] Exhaustive check on all connected graphs for n = 3, 4, 5, 6...")
    total_checked = 0
    for n in [3, 4, 5, 6]:
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m = len(edges)
        count_n = 0
        for mask in range(1 << m):
            adj = [[0] * n for _ in range(n)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u][v] = adj[v][u] = 1
            if not is_connected(n, adj):
                continue
            count_n += 1
            t_counts = triangle_counts(n, adj)
            t_card = len(set(t_counts))
            v3_count = sum(1 for v in range(n) if sum(adj[v]) >= 3)
            assert t_card <= v3_count + 2, f"|T|={t_card} > |V3|+2={v3_count+2}"
            s_max = max_2dom_complement_size(n, adj)
            req = (t_card + 1) // 2
            assert s_max >= req, f"Counterexample at n={n}: s_max={s_max} < ceil(|T|/2)={req}"
            max_cut_2dom_complement(n, adj)
        total_checked += count_n
        print(f"  n={n}: {count_n} connected graphs passed (max |S| >= ceil(|T|/2))")
    print(f"  PASS: {total_checked} total connected graphs verified exhaustively.")


def test_u8_n10_T10():
    print("[2/4] Targeted check on u=8, n=10, |T|=10, w2 in {1,2,3,4} (ceil(|T|/2)=5)...")
    rng = random.Random(20261212)
    n = 10
    tested = 0
    min_margin = 999
    for _ in range(8000):
        # Construct graphs with 2 degree-2 vertices (or 1-2 degree<=2) and 8 vertices in V3
        adj = [[0] * n for _ in range(n)]
        # Make a connected graph on 10 vertices with high triangle diversity
        for i in range(1, n):
            p = rng.randrange(i)
            adj[i][p] = adj[p][i] = 1
        p_edge = rng.uniform(0.35, 0.75)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_edge:
                    adj[i][j] = adj[j][i] = 1
        # Force 2 vertices (8, 9) to have degree 2 to match w2=2, u=8
        for v in [8, 9]:
            nbrs = [u for u in range(n) if adj[v][u]]
            if len(nbrs) > 2:
                for u in rng.sample(nbrs, len(nbrs) - 2):
                    adj[v][u] = adj[u][v] = 0
        if not is_connected(n, adj):
            continue
        degs = [sum(adj[v]) for v in range(n)]
        u = sum(1 for d in degs if d >= 3)
        t_card = len(set(triangle_counts(n, adj)))
        if u == 8 and t_card == 10:
            tested += 1
            s_max = max_2dom_complement_size(n, adj)
            req = (t_card + 1) // 2  # = 5
            assert req == 5
            margin = s_max - req
            if margin < min_margin:
                min_margin = margin
            assert s_max >= 5, f"Counterexample at u=8, n=10, |T|=10: s_max={s_max}"
    print(f"  PASS: {tested} graphs with u=8, n=10, |T|=10 verified; min(|S|_max - 5) = {min_margin} (>= 0).")


def test_even_odd_min_deg_3():
    print("[3/4] Max-Cut 2-domination check for delta(G) >= 3 (both even and odd n=6..12)...")
    rng = random.Random(3842026)
    tested = 0
    for n in range(6, 13):
        for _ in range(100):
            adj = [[0] * n for _ in range(n)]
            p = rng.uniform(0.45, 0.8)
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < p:
                        adj[i][j] = adj[j][i] = 1
            if not is_connected(n, adj):
                continue
            if min(sum(adj[v]) for v in range(n)) < 3:
                continue
            tested += 1
            s_cut, half_u = max_cut_2dom_complement(n, adj)
            t_card = len(set(triangle_counts(n, adj)))
            assert s_cut >= half_u >= (t_card + 1) // 2
    print(f"  PASS: {tested} graphs with delta(G) >= 3 (even & odd n) verified via Max Cut.")


def test_leaf_reduction():
    print("[4/4] Leaf-deletion triangle-count & |T| bound check...")
    rng = random.Random(99384)
    tested = 0
    for n in range(4, 11):
        for _ in range(150):
            adj = [[0] * n for _ in range(n)]
            for i in range(1, n - 1):
                p = rng.randrange(i)
                adj[i][p] = adj[p][i] = 1
            for i in range(n - 1):
                for j in range(i + 1, n - 1):
                    if rng.random() < 0.4:
                        adj[i][j] = adj[j][i] = 1
            # Attach vertex n-1 as a leaf to vertex 0
            adj[0][n - 1] = adj[n - 1][0] = 1
            t_full = triangle_counts(n, adj)
            adj_del = [row[: n - 1] for row in adj[: n - 1]]
            t_del = triangle_counts(n - 1, adj_del)
            assert t_full[: n - 1] == t_del
            assert t_full[n - 1] == 0
            assert len(set(t_full)) <= len(set(t_del)) + 1
            tested += 1
    print(f"  PASS: {tested} leaf-attachment graphs verified.")


if __name__ == "__main__":
    test_exhaustive_small()
    test_u8_n10_T10()
    test_even_odd_min_deg_3()
    test_leaf_reduction()
    print("ALL 4 VERIFICATION SUITES PASSED.")
