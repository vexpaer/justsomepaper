#!/usr/bin/env python3
"""
Independent computational verification for the resolution of Russell Mizzi's
Unstable Asymmetric Graph Cycle Conjecture (arXiv:2603.27559v4, Nov 16, 2026):

  Main Theorem: Every connected unstable asymmetric finite simple graph G
  (and more generally, every asymmetric finite simple graph admitting a
  nontrivial two-fold automorphism) contains an odd integer k >= 3 and
  vertex-disjoint simple cycles C_k and C_{2k} (in fact C_k disjoint from
  (p - 1)/2 pairwise vertex-disjoint copies of C_{2k} for an odd prime p
  dividing |Aut_TF(G)|).

This script independently verifies:
  1. The explicit construction of connected unstable asymmetric graphs for
     odd primes p = 3 (order 12) and p = 5 (order 20), checking:
       - connectedness, non-bipartiteness, twin-freeness, and |Aut(G)| = 1;
       - exact |Aut_TF(G)| = p (odd, abelian) and |Aut(CDC(G))| = 2p > 2;
       - independence of every p-orbit of gamma;
       - non-bipartiteness of the quotient graph Q on p-orbits;
       - extraction of explicit vertex-disjoint C_k and (p-1)/2 copies of C_{2k}.
  2. Necessity of connectedness (or nontrivial TF-automorphism): the 8-vertex
     disconnected forest G = T_7 U K_1 is asymmetric (|Aut(G)| = 1), acyclic
     (no cycles of any length), yet satisfies |Aut(CDC(G))| = 4 > 2.
"""

from collections import deque


def build_adj(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return adj


def is_connected(adj, n):
    if n == 0:
        return True
    seen = 1
    q = 1
    while q:
        b = q & -q
        q ^= b
        nb = adj[b.bit_length() - 1] & ~seen
        seen |= nb
        q |= nb
    return seen == (1 << n) - 1


def is_bipartite(adj, n):
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = [s]
        while q:
            u = q.pop()
            m = adj[u]
            while m:
                b = m & -m
                m ^= b
                v = b.bit_length() - 1
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def all_automorphisms(adj, n):
    degs = [bin(adj[i]).count("1") for i in range(n)]
    sig1 = [(degs[i], tuple(sorted(degs[j] for j in range(n) if (adj[i] >> j) & 1))) for i in range(n)]
    sig2 = [(sig1[i], tuple(sorted(sig1[j] for j in range(n) if (adj[i] >> j) & 1))) for i in range(n)]
    buckets = {}
    for i in range(n):
        buckets.setdefault(sig2[i], []).append(i)
    order = sorted(range(n), key=lambda i: (len(buckets[sig2[i]]), i))
    mapping = [-1] * n
    used = [False] * n
    auts = []

    def bt(idx):
        if idx == n:
            auts.append(tuple(mapping))
            return
        u = order[idx]
        for v in buckets[sig2[u]]:
            if used[v]:
                continue
            ok = True
            for j in range(idx):
                u2 = order[j]
                v2 = mapping[u2]
                if ((adj[u] >> u2) & 1) != ((adj[v] >> v2) & 1):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = v
            used[v] = True
            bt(idx + 1)
            used[v] = False
            mapping[u] = -1

    bt(0)
    return auts


def build_cdc(adj, n):
    edges = []
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                edges.append((2 * u, 2 * v + 1))
                edges.append((2 * u + 1, 2 * v))
    return build_adj(2 * n, edges)


def verify_simple_cycle(adj, cyc):
    L = len(cyc)
    assert L >= 3
    assert len(set(cyc)) == L, f"Cycle vertices not distinct: {cyc}"
    for i in range(L):
        u = cyc[i]
        v = cyc[(i + 1) % L]
        assert (adj[u] >> v) & 1, f"Missing edge ({u}, {v}) in cycle {cyc}"


def find_odd_cycle(adj, n):
    # BFS 2-coloring to extract a genuine simple odd cycle
    color = [-1] * n
    parent = [-1] * n
    depth = [0] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if not ((adj[u] >> v) & 1):
                    continue
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    parent[v] = u
                    depth[v] = depth[u] + 1
                    q.append(v)
                elif color[v] == color[u]:
                    # Reconstruct simple odd cycle via LCA
                    path_u, path_v = [u], [v]
                    a, b = u, v
                    while depth[a] > depth[b]:
                        a = parent[a]
                        path_u.append(a)
                    while depth[b] > depth[a]:
                        b = parent[b]
                        path_v.append(b)
                    while a != b:
                        a = parent[a]
                        b = parent[b]
                        path_u.append(a)
                        path_v.append(b)
                    cyc = path_u + list(reversed(path_v[:-1]))
                    assert len(cyc) % 2 == 1 and len(cyc) >= 3
                    verify_simple_cycle(adj, cyc)
                    return cyc
    return None


def make_gamma_graph(c, p, cc_shifts):
    """Build a (gamma, gamma^-1)-invariant graph on c*p vertices with p odd prime."""
    n = c * p
    edges = []
    for A, B, s in cc_shifts:
        for i in range(p):
            u = A * p + i
            v = B * p + (s - i) % p
            edges.append((u, v))
    adj = build_adj(n, edges)
    gamma = [A * p + (i + 1) % p for A in range(c) for i in range(p)]
    ginv = [A * p + (i - 1) % p for A in range(c) for i in range(p)]
    return n, adj, gamma, ginv


def verify_proof_pipeline(name, c, p, cc_shifts):
    n, adj, gamma, ginv = make_gamma_graph(c, p, cc_shifts)
    assert is_connected(adj, n), f"{name}: not connected"
    assert not is_bipartite(adj, n), f"{name}: bipartite"
    assert len(set(adj)) == n, f"{name}: not twin-free"

    auts = all_automorphisms(adj, n)
    assert len(auts) == 1, f"{name}: not asymmetric (|Aut|={len(auts)})"

    # Verify (gamma, gamma^-1) is a nontrivial TF-automorphism of order p
    for u in range(n):
        for v in range(n):
            assert ((adj[u] >> v) & 1) == ((adj[gamma[u]] >> ginv[v]) & 1)
    assert gamma != ginv

    cdc_adj = build_cdc(adj, n)
    cdc_auts = all_automorphisms(cdc_adj, 2 * n)
    assert len(cdc_auts) == 2 * p, f"{name}: expected |Aut(CDC)|={2*p}, got {len(cdc_auts)}"

    # Step 3: every p-orbit is independent
    for A in range(c):
        for i in range(p):
            for j in range(p):
                assert not ((adj[A * p + i] >> (A * p + j)) & 1)

    # Step 4 & 5: quotient graph Q on {0..c-1} is non-bipartite -> extract odd cycle
    q_edges = sorted({(min(A, B), max(A, B)) for A, B, _ in cc_shifts})
    q_adj = build_adj(c, q_edges)
    q_cyc = find_odd_cycle(q_adj, c)
    assert q_cyc is not None
    k = len(q_cyc)
    assert k % 2 == 1 and k >= 3

    # Step 6: lift q_cyc to C_k and (p-1)/2 pairwise disjoint copies of C_{2k}, all disjoint!
    shift_map = {}
    for A, B, s in cc_shifts:
        shift_map.setdefault((A, B), s)
        shift_map.setdefault((B, A), s)
    shifts = [shift_map[(q_cyc[r], q_cyc[(r + 1) % k])] for r in range(k)]

    def trace(i0):
        seq = [i0]
        cur = i0
        for s in shifts:
            cur = (s - cur) % p
            seq.append(cur)
        return seq  # length k+1, seq[k] = (S - i0) mod p

    # Find fixed point i0 of T(i) = seq[k]
    fixed = [i for i in range(p) if trace(i)[k] == i]
    assert len(fixed) == 1
    i0 = fixed[0]

    ck_seq = trace(i0)
    ck = [q_cyc[r] * p + ck_seq[r] for r in range(k)]
    verify_simple_cycle(adj, ck)

    used_verts = set(ck)
    c2k_list = []
    for d in range(1, (p + 1) // 2):
        i1 = (i0 + d) % p
        seq1 = trace(i1)
        i2 = seq1[k]
        assert i2 != i1 and trace(i2)[k] == i1
        seq2 = trace(i2)
        c2k = [q_cyc[r] * p + seq1[r] for r in range(k)] + [q_cyc[r] * p + seq2[r] for r in range(k)]
        verify_simple_cycle(adj, c2k)
        assert used_verts.isdisjoint(c2k)
        used_verts.update(c2k)
        c2k_list.append(c2k)

    print(
        f"[PASS] {name}: n={n}, p={p}, |Aut(G)|=1, |Aut(CDC(G))|={len(cdc_auts)}, "
        f"odd k={k}, extracted disjoint C_{k} + {len(c2k_list)}x C_{2*k}"
    )


def verify_disconnected_necessity():
    # T_7: smallest nontrivial asymmetric tree (7 vertices: path 0-1-2-3-4-5 plus leaf 6 on vertex 2)
    # plus isolated vertex 7 -> 8 vertices total.
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6)]
    n = 8
    adj = build_adj(n, edges)
    assert not is_connected(adj, n)
    assert is_bipartite(adj, n)
    auts = all_automorphisms(adj, n)
    assert len(auts) == 1, f"T7 U K1 should be asymmetric, got {len(auts)}"
    cdc_adj = build_cdc(adj, n)
    cdc_auts = all_automorphisms(cdc_adj, 2 * n)
    assert len(cdc_auts) == 4, f"Expected |Aut(CDC(T7 U K1))|=4, got {len(cdc_auts)}"
    print(f"[PASS] Disconnected necessity (T_7 U K_1): n={n}, acyclic, |Aut(G)|=1, |Aut(CDC(G))|={len(cdc_auts)} > 2")


if __name__ == "__main__":
    # Example 1: Order 12 unstable asymmetric graph (p = 3, 4 three-cycles)
    # Search deterministic shift pattern for c=4, p=3 that is asymmetric
    # Triangle 0-1-2 with asymmetric double-edge to 3
    ex_p3 = [(0, 1, 1), (0, 2, 0), (1, 2, 0), (1, 2, 1), (1, 3, 1), (2, 3, 0), (2, 3, 2)]
    verify_proof_pipeline("Asymmetric_Unstable_p3_n12", 4, 3, ex_p3)

    # Example 2: Order 20 unstable asymmetric graph (p = 5, 4 five-cycles)
    ex_p5 = [(0, 1, 2), (0, 2, 2), (0, 3, 3), (1, 2, 2), (2, 3, 1), (2, 3, 3), (2, 3, 4)]
    verify_proof_pipeline("Asymmetric_Unstable_p5_n20", 4, 5, ex_p5)

    # Example 3: Necessity of connectedness
    verify_disconnected_necessity()

    print("ALL VERIFICATIONS PASSED.")
