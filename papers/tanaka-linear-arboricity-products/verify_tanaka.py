#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the complete resolution of
Problems 4.1 and 4.2 of Yuina Tanaka:
  "Towards the linear arboricity conjecture: graph products",
  Journal of Combinatorial Mathematics and Combinatorial Computing 130 (2026),
  79-87, DOI 10.61091/jcmcc130-05.

Verifies:
1. Problem 4.1: P_2 ⊠ K_m ≅ K_{2m} Walecki zigzag decomposition into m linear
   forests for all m in 2..15, matching the edge-count lower bound m.
2. Problem 4.2(a),(b),(c): Exact matching-based linear-forest decompositions of
   P_n □ T, P_n × T, and P_n ⊠ T for n in {2, 3, 4, 5} across structured and
   50 deterministic random finite trees T with odd maximum degree Δ(T) = 2k + 1.
3. P_2 □ T dichotomy witnesses: la(P_2 □ K_2) = 2 = k + 2 (k = 0) and
   la(P_2 □ K_{1,3}) = 2 = k + 1 (k = 1).
"""

from collections import defaultdict, deque
import random
import sys


def is_linear_forest(edges):
    """Return (True, 'ok') iff `edges` is an acyclic graph of max degree <= 2."""
    adj = defaultdict(set)
    for u, v in edges:
        if u == v:
            return False, f"self-loop at {u}"
        adj[u].add(v)
        adj[v].add(u)
    for u, nbrs in adj.items():
        if len(nbrs) > 2:
            return False, f"deg({u}) = {len(nbrs)} > 2"
    visited = set()
    for start in adj:
        if start in visited:
            continue
        stack = [(start, None)]
        while stack:
            u, parent = stack.pop()
            if u in visited:
                return False, f"cycle detected at {u}"
            visited.add(u)
            for w in adj[u]:
                if w != parent:
                    stack.append((w, u))
    return True, "ok"


def verify_decomp(all_edges, color_classes, expected_k, label):
    assert len(color_classes) == expected_k, f"{label}: expected {expected_k} classes, got {len(color_classes)}"
    seen = set()
    for idx, cls in enumerate(color_classes):
        ok, msg = is_linear_forest(cls)
        assert ok, f"{label} class {idx} not a linear forest: {msg}"
        for u, v in cls:
            e = (u, v) if u < v else (v, u)
            assert e not in seen, f"{label}: duplicate edge {e}"
            seen.add(e)
    all_norm = {(u, v) if u < v else (v, u) for u, v in all_edges}
    assert seen == all_norm, f"{label}: edge cover mismatch (missing={len(all_norm - seen)}, extra={len(seen - all_norm)})"


def analyze_tree(V, tree_edges):
    """Compute Δ(T), bipartition parity, and proper Δ(T)-edge-coloring (matchings)."""
    adj = defaultdict(list)
    for u, v in tree_edges:
        adj[u].append(v)
        adj[v].append(u)
    Delta = max((len(adj[u]) for u in range(V)), default=0)
    dist = [-1] * V
    parent = [-1] * V
    dist[0] = 0
    q = deque([0])
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = dist[u] + 1
                parent[w] = u
                q.append(w)
    assert len(order) == V, "Graph is not connected"
    assert len(tree_edges) == V - 1, "Graph is not a tree"
    parity = [d % 2 == 0 for d in dist]
    for u, v in tree_edges:
        assert parity[u] != parity[v]

    edge_color = {}
    for u in order:
        used = set()
        if parent[u] != -1:
            e = (min(u, parent[u]), max(u, parent[u]))
            used.add(edge_color[e])
        c = 0
        for w in adj[u]:
            if parent[w] == u:
                while c in used:
                    c += 1
                assert c < Delta
                edge_color[(min(u, w), max(u, w))] = c
                used.add(c)

    matchings = [[] for _ in range(Delta)]
    for e, c in edge_color.items():
        matchings[c].append(e)
    return Delta, parity, matchings


def verify_tree_products(name, V, tree_edges, ns=(2, 3, 4, 5)):
    Delta, parity, M = analyze_tree(V, tree_edges)
    assert Delta % 2 == 1, f"{name}: Δ={Delta} is not odd"
    k = (Delta - 1) // 2

    for n in ns:
        cart_edges = [((i, u), (i, v)) for i in range(n) for u, v in tree_edges] + [
            ((i, u), (i + 1, u)) for i in range(n - 1) for u in range(V)
        ]
        dir_edges = []
        for i in range(n - 1):
            for u, v in tree_edges:
                dir_edges.append(((i, u), (i + 1, v)))
                dir_edges.append(((i, v), (i + 1, u)))
        strong_edges = cart_edges + dir_edges

        # 4.2(a) Cartesian P_n □ T: k + 2 linear forests
        cart_classes = [[] for _ in range(k + 2)]
        for i in range(n):
            for t in range(k):
                for u, v in M[2 * t] + M[2 * t + 1]:
                    cart_classes[t].append(((i, u), (i, v)))
            for u, v in M[2 * k]:
                cart_classes[k].append(((i, u), (i, v)))
        for i in range(n - 1):
            for u in range(V):
                cart_classes[k + 1].append(((i, u), (i + 1, u)))
        verify_decomp(cart_edges, cart_classes, k + 2, f"{name} P_{n} □ T")

        # 4.2(b) Direct P_n × T
        if n >= 3:
            dir_classes = [[] for _ in range(2 * k + 1)]
            for r in range(2 * k + 1):
                for i in range(n - 1):
                    for u, v in M[r]:
                        dir_classes[r].append(((i, u), (i + 1, v)))
                        dir_classes[r].append(((i, v), (i + 1, u)))
            verify_decomp(dir_edges, dir_classes, 2 * k + 1, f"{name} P_{n} × T")
        else:
            dir_classes = [[] for _ in range(k + 1)]
            for t in range(k):
                for u, v in M[2 * t] + M[2 * t + 1]:
                    dir_classes[t].append(((0, u), (1, v)))
                    dir_classes[t].append(((0, v), (1, u)))
            for u, v in M[2 * k]:
                dir_classes[k].append(((0, u), (1, v)))
                dir_classes[k].append(((0, v), (1, u)))
            verify_decomp(dir_edges, dir_classes, k + 1, f"{name} P_2 × T")

        # 4.2(c) Strong P_n ⊠ T
        if n >= 3:
            verify_decomp(strong_edges, cart_classes + dir_classes, 3 * k + 3, f"{name} P_{n} ⊠ T")
        else:
            strong_classes = [[] for _ in range(2 * k + 2)]
            for t in range(k):
                for u, v in M[2 * t] + M[2 * t + 1]:
                    strong_classes[t].append(((0, u), (0, v)))
                    strong_classes[t].append(((1, u), (1, v)))
                    strong_classes[k + t].append(((0, u), (1, v)))
                    strong_classes[k + t].append(((0, v), (1, u)))
            matched = set()
            for u, v in M[2 * k]:
                if not parity[u]:
                    u, v = v, u
                assert parity[u] and not parity[v]
                matched.add(u)
                matched.add(v)
                strong_classes[2 * k].extend([((0, u), (0, v)), ((0, v), (1, u)), ((1, u), (1, v))])
                strong_classes[2 * k + 1].extend([((0, v), (1, v)), ((1, v), (0, u)), ((0, u), (1, u))])
            for u in range(V):
                if u not in matched:
                    strong_classes[2 * k + 1].append(((0, u), (1, u)))
            verify_decomp(strong_edges, strong_classes, 2 * k + 2, f"{name} P_2 ⊠ T")


def random_odd_delta_tree(rng, V):
    while True:
        edges = []
        deg = [0] * V
        for i in range(1, V):
            p = rng.randrange(i)
            edges.append((p, i))
            deg[p] += 1
            deg[i] += 1
        if max(deg) % 2 == 1:
            return edges, max(deg)


def main():
    print("=== 1. Problem 4.1: P_2 ⊠ K_m ≅ K_{2m} (m = 2..15) ===")
    for m in range(2, 16):
        N = 2 * m
        all_edges = [(u, v) for u in range(N) for v in range(u + 1, N)]
        classes = [[] for _ in range(m)]
        for u, v in all_edges:
            classes[((u + v) % N) // 2].append((u, v))
        verify_decomp(all_edges, classes, m, f"P_2 ⊠ K_{m}")
    print("Verified Walecki zigzag decomposition of P_2 ⊠ K_m into m linear forests for all m in 2..15.")

    print("\n=== 2. Problem 4.2: Structured Odd-Delta Trees (n = 2..5) ===")
    structured = [
        ("K_2 (Δ=1)", 2, [(0, 1)]),
        ("K_{1,3} (Δ=3)", 4, [(0, 1), (0, 2), (0, 3)]),
        ("K_{1,5} (Δ=5)", 6, [(0, i) for i in range(1, 6)]),
        ("K_{1,7} (Δ=7)", 8, [(0, i) for i in range(1, 8)]),
        ("K_{1,9} (Δ=9)", 10, [(0, i) for i in range(1, 10)]),
        ("BinaryTree_15 (Δ=3)", 15, [(i, 2 * i + 1) for i in range(7)] + [(i, 2 * i + 2) for i in range(7)]),
        ("DoubleStar (Δ=3)", 8, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7)]),
        ("Caterpillar (Δ=5)", 13, [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 8), (1, 9), (1, 10), (2, 11), (2, 12)]),
    ]
    for name, V, edges in structured:
        verify_tree_products(name, V, edges)
        print(f"  PASS: {name}")

    print("\n=== 3. Problem 4.2: 50 Deterministic Random Odd-Delta Trees (n = 2..5) ===")
    rng = random.Random(20261204)
    deltas = defaultdict(int)
    for idx in range(50):
        V = rng.randint(4, 24)
        edges, Delta = random_odd_delta_tree(rng, V)
        deltas[Delta] += 1
        verify_tree_products(f"RandomTree_{idx}", V, edges)
    print(f"  PASS: All 50 random odd-Δ trees verified (Δ distribution: {dict(sorted(deltas.items()))}).")

    print("\n=== 4. P_2 □ T Dichotomy Witnesses ===")
    # P_2 □ K_2 = C_4 (4 vertices, 4 edges => cannot be 1 linear forest, needs 2 = k + 2)
    c4_edges = [((0, 0), (0, 1)), ((1, 0), (1, 1)), ((0, 0), (1, 0)), ((0, 1), (1, 1))]
    assert not is_linear_forest(c4_edges)[0]
    # P_2 □ K_{1,3} (k = 1, Δ = 4) decomposes into 2 = k + 1 linear forests
    star3_edges = [((0, 0), (0, 1)), ((0, 0), (0, 2)), ((0, 0), (0, 3)),
                   ((1, 0), (1, 1)), ((1, 0), (1, 2)), ((1, 0), (1, 3)),
                   ((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))]
    f0 = [((0, 1), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 2)), ((1, 2), (0, 2)), ((0, 3), (1, 3))]
    f1 = [((0, 2), (0, 0)), ((0, 0), (0, 3)), ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (1, 3))]
    verify_decomp(star3_edges, [f0, f1], 2, "P_2 □ K_{1,3} (2-decomp)")
    print("  PASS: la(P_2 □ K_2) = 2 = k + 2 and la(P_2 □ K_{1,3}) = 2 = k + 1.")

    print("\nALL CHECKS PASSED SUCCESSFULLY!")
    return 0


if __name__ == "__main__":
    sys.exit(main())

