#!/usr/bin/env python3
"""
Independent zero-dependency verification script for the complete proof of
Andrew Vince (2017), Conjecture 3 ("Counting connected sets and connected
partitions of a graph", Australas. J. Combin. 67(2):281-293).

Verifies on a suite of standard and random graphs:
1. Exact computation of P(G) (number of connected vertex partitions) via
   Bell-partition enumeration + BFS connectivity test.
2. For every subset R <= V(G), the star-partition injection yields
   prod_{v not in R} (|N(v) cap R| + 1) distinct connected partitions, hence <= P(G).
3. The universal degree-product bound P(G)^4 >= prod_{v in V(G)} (d_G(v) + 1)
   and minimum-degree bound P(G)^4 >= (delta(G) + 1)^n.
"""

import math
import random
import sys
from collections import deque


def is_connected_subset(adj, subset):
    if len(subset) <= 1:
        return True
    s_set = set(subset)
    start = subset[0]
    visited = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w in s_set and w not in visited:
                visited.add(w)
                q.append(w)
    return len(visited) == len(s_set)


def all_set_partitions(n):
    """Yield all set partitions of {0, ..., n-1} as tuples of sorted tuples."""
    if n == 0:
        yield ()
        return
    for p in all_set_partitions(n - 1):
        for i in range(len(p)):
            yield p[:i] + (p[i] + (n - 1,),) + p[i + 1:]
        yield p + ((n - 1,),)


def exact_connected_partitions(adj):
    n = len(adj)
    count = 0
    for part in all_set_partitions(n):
        if all(is_connected_subset(adj, block) for block in part):
            count += 1
    return count


def verify_graph(name, adj):
    n = len(adj)
    # Check simple undirected graph
    for u in range(n):
        assert u not in adj[u]
        for v in adj[u]:
            assert u in adj[v]

    P = exact_connected_partitions(adj)
    degs = [len(adj[u]) for u in range(n)]
    delta = min(degs) if n > 0 else 0
    deg_prod = math.prod(d + 1 for d in degs)

    # Verify star-partition lower bound for EVERY subset R <= V(G)
    max_star = 0
    for mask in range(1 << n):
        R = {v for v in range(n) if (mask >> v) & 1}
        val = 1
        for v in range(n):
            if v not in R:
                d_R = sum(1 for u in adj[v] if u in R)
                val *= (d_R + 1)
        assert val <= P, f"Star bound violated on {name} for R={R}: {val} > {P}"
        if val > max_star:
            max_star = val

    # Verify main theorems
    assert P ** 4 >= deg_prod, f"Degree-product bound failed on {name}"
    assert P ** 4 >= (delta + 1) ** n, f"Min-degree bound failed on {name}"

    print(
        f"  {name:18s}: n={n}, delta={delta}, P(G)={P:6d}, "
        f"max_star={max_star:5d}, P(G)^(1/n)={P**(1/n):.3f} >= (delta+1)^(1/4)={(delta+1)**0.25:.3f}"
    )
    return P


def make_complete(n):
    return [[v for v in range(n) if v != u] for u in range(n)]


def make_cycle(n):
    return [[(u - 1) % n, (u + 1) % n] for u in range(n)]


def make_path(n):
    return [[v for v in (u - 1, u + 1) if 0 <= v < n] for u in range(n)]


def make_wheel(n_rim):
    # n_rim + 1 vertices; hub = n_rim
    adj = [[(u - 1) % n_rim, (u + 1) % n_rim, n_rim] for u in range(n_rim)]
    adj.append(list(range(n_rim)))
    return adj


def make_complete_bipartite(a, b):
    adj = [list(range(a, a + b)) for _ in range(a)]
    adj += [list(range(a)) for _ in range(b)]
    return adj


def make_cube_q3():
    return [[u ^ (1 << b) for b in range(3)] for u in range(8)]


def make_disjoint_cliques(k, s):
    n = k * s
    adj = [[] for _ in range(n)]
    for c in range(k):
        base = c * s
        for i in range(s):
            adj[base + i] = [base + j for j in range(s) if j != i]
    return adj


def main():
    print("Verifying Vince (2017) Conjecture 3 quantitative bounds:")
    assert verify_graph("P_6 (path)", make_path(6)) == 32
    assert verify_graph("C_6 (cycle)", make_cycle(6)) == 58
    assert verify_graph("W_5 (wheel)", make_wheel(5)) == 34 + 89 - 5
    verify_graph("K_5 (complete)", make_complete(5))
    verify_graph("K_6 (complete)", make_complete(6))
    verify_graph("K_7 (complete)", make_complete(7))
    verify_graph("K_{3,3}", make_complete_bipartite(3, 3))
    verify_graph("K_{3,4}", make_complete_bipartite(3, 4))
    verify_graph("Q_3 (3-cube)", make_cube_q3())
    verify_graph("2 K_3", make_disjoint_cliques(2, 3))
    verify_graph("2 K_4", make_disjoint_cliques(2, 4))

    rng = random.Random(20261202)
    for trial in range(15):
        n = rng.randint(4, 8)
        p = rng.uniform(0.3, 0.85)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    adj[u].append(v)
                    adj[v].append(u)
        verify_graph(f"Random_{trial+1}", adj)

    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
