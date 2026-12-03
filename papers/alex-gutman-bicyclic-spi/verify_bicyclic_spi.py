#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verifier for the proof of Conjecture 4.1
of Liju Alex, Ivan Gutman, Dariush Heidari, and Mohammadreza Rostami,
"On the square PI index of graphs", Discrete Mathematics Letters 16 (2025), 73-79
(DOI: 10.47443/dml.2025.118), strengthened to all orders n >= 5.
"""

from collections import deque
from itertools import combinations, permutations
import math


def bfs_dist(n, adj, s):
    d = [-1] * n
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if d[v] == -1:
                d[v] = d[u] + 1
                q.append(v)
    return d


def is_connected(n, adj):
    return all(x >= 0 for x in bfs_dist(n, adj, 0))


def compute_spi(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dists = [bfs_dist(n, adj, i) for i in range(n)]
    total = 0
    for u, v in edges:
        nu = sum(1 for x in range(n) if dists[x][u] < dists[x][v])
        nv = sum(1 for x in range(n) if dists[x][v] < dists[x][u])
        total += nu * nu + nv * nv
    return total


def bstar_edges(n):
    assert n >= 5
    edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    for i in range(5, n):
        edges.append((2, i))
    return edges


def canonical_key(n, edges):
    best = None
    for p in permutations(range(n)):
        remapped = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in edges))
        if best is None or remapped < best:
            best = remapped
    return best


# The 17 canonical bicyclic 2-cores with |E(B0)| <= 8 (4 <= |V(B0)| <= 7)
BASES_17 = [
    ("Theta(2,2,1)", 4, [(0,1),(0,2),(2,1),(0,3),(3,1)]),
    ("Infty(3,3)",   5, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]),
    ("Theta(2,2,2)", 5, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]),
    ("Theta(3,2,1)", 5, [(0,1),(0,2),(2,3),(3,1),(0,4),(4,1)]),
    ("Infty(4,3)",   6, [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,0)]),
    ("Infty(3,3;1)", 6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3)]),
    ("Theta(3,2,2)", 6, [(0,2),(2,3),(3,1),(0,4),(4,1),(0,5),(5,1)]),
    ("Theta(3,3,1)", 6, [(0,1),(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]),
    ("Theta(4,2,1)", 6, [(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,1)]),
    ("Infty(5,3)",   7, [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6),(6,0)]),
    ("Infty(4,4)",   7, [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)]),
    ("Infty(3,3;2)", 7, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,6),(6,3)]),
    ("Infty(4,3;1)", 7, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,4),(0,4)]),
    ("Theta(4,2,2)", 7, [(0,2),(2,3),(3,4),(4,1),(0,5),(5,1),(0,6),(6,1)]),
    ("Theta(3,3,2)", 7, [(0,2),(2,3),(3,1),(0,4),(4,5),(5,1),(0,6),(6,1)]),
    ("Theta(4,3,1)", 7, [(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,6),(6,1)]),
    ("Theta(5,2,1)", 7, [(0,1),(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(6,1)]),
]


def main():
    print("=== 1. Exact SPI(B*_n) = n^3 - n^2 - 16n + 58 for n = 5..25 ===")
    for n in range(5, 26):
        val = compute_spi(n, bstar_edges(n))
        formula = n ** 3 - n ** 2 - 16 * n + 58
        assert val == formula, f"Mismatch at n={n}: {val} vs {formula}"
    print("PASS: Exact formula verified for all n in [5, 25].\n")

    print("=== 2. Exhaustive 2-core enumeration for m0 in {4, 5, 6, 7} ===")
    all_core_keys = set()
    for m0, expected_cnt in [(4, 1), (5, 3), (6, 5), (7, 8)]:
        seen = set()
        for edges in combinations(combinations(range(m0), 2), m0 + 1):
            deg = [0] * m0
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            if min(deg) < 2:
                continue
            adj = [[] for _ in range(m0)]
            for u, v in edges:
                adj[u].append(v)
                adj[v].append(u)
            if is_connected(m0, adj):
                seen.add(canonical_key(m0, edges))
        assert len(seen) == expected_cnt, f"m0={m0}: got {len(seen)}, expected {expected_cnt}"
        all_core_keys |= {(m0, k) for k in seen}
        print(f"  m0={m0} (|E|={m0+1}): {len(seen)} non-isomorphic bicyclic 2-cores")
    canon_keys = {(m, canonical_key(m, edges)) for _, m, edges in BASES_17}
    assert all_core_keys == canon_keys
    print("PASS: Exact 1-to-1 match with the 17 canonical 2-cores.\n")

    print("=== 3. Pair-separation & quadratic defect polynomials for all 17 bases ===")
    print(f"{'Base':<14} {'m0':>2} {'|E|':>3}  {'Sep':>3}  {'Min diff in t = n - m0 >= 0'}")
    for name, m, edges in BASES_17:
        adj = [[] for _ in range(m)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        assert is_connected(m, adj) and len(edges) == m + 1
        dists = [bfs_dist(m, adj, i) for i in range(m)]
        # Check pair separation
        for i in range(m):
            for j in range(i + 1, m):
                sep = any(
                    ((dists[i][u] < dists[i][v]) != (dists[j][u] < dists[j][v]))
                    or ((dists[i][v] < dists[i][u]) != (dists[j][v] < dists[j][u]))
                    for u, v in edges
                )
                assert sep, f"{name}: vertices {i},{j} not separated"
        best_poly = None
        for v0 in range(m):
            A = B = C = 0
            for u, v in edges:
                cu = sum(1 for x in range(m) if dists[x][u] < dists[x][v])
                cv = sum(1 for x in range(m) if dists[x][v] < dists[x][u])
                su = 1 if dists[v0][u] < dists[v0][v] else 0
                sv = 1 if dists[v0][v] < dists[v0][u] else 0
                A += 1 - su - sv
                B += 2 * (m - 1) - 2 * cu * su - 2 * cv * sv
                C += (m - 1) ** 2 + 1 - cu * cu - cv * cv
            B_diff = B - 16
            C_diff = C - (16 * m - 56)
            if name == "Theta(2,2,2)" and v0 in (2, 3, 4):
                assert (A, B_diff, C_diff) == (0, 0, 0)
            elif name == "Theta(2,2,2)" and v0 in (0, 1):
                assert (A, B_diff, C_diff) == (0, 2, 0)
            else:
                assert A >= 0 and B_diff >= 0 and C_diff > 0, (name, v0, A, B_diff, C_diff)
            if best_poly is None or (A, B_diff, C_diff) < best_poly:
                best_poly = (A, B_diff, C_diff)
        A, B_diff, C_diff = best_poly
        print(f"{name:<14} {m:>2} {len(edges):>3}  YES  {A}t^2 + {B_diff}t + {C_diff}")
    print("PASS: All 17 bases satisfy strict convexity and exact quadratic dominance.\n")

    print("=== 4. Exhaustive verification over ALL labeled bicyclic graphs (n = 5, 6, 7) ===")
    for n in [5, 6, 7]:
        all_pairs = list(combinations(range(n), 2))
        bstar_val = n ** 3 - n ** 2 - 16 * n + 58
        max_spi = -1
        max_cnt = 0
        total_bicyclic = 0
        for edges in combinations(all_pairs, n + 1):
            adj = [[] for _ in range(n)]
            for u, v in edges:
                adj[u].append(v)
                adj[v].append(u)
            if not is_connected(n, adj):
                continue
            total_bicyclic += 1
            val = compute_spi(n, edges)
            if val > max_spi:
                max_spi = val
                max_cnt = 1
            elif val == max_spi:
                max_cnt += 1
        expected_labeled = math.factorial(n) // (12 if n == 5 else 4 * math.factorial(n - 5))
        assert max_spi == bstar_val and max_cnt == expected_labeled
        print(f"  n={n}: {total_bicyclic} labeled bicyclic graphs, max SPI = {max_spi}, "
              f"maximizers = {max_cnt} (all isomorphic to B*_{n})")
    print("PASS: All exhaustive checks succeeded!")


if __name__ == "__main__":
    main()
