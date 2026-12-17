#!/usr/bin/env python3
"""
Independent reproducible verification for Partial Progress on
Written on the Wall II Conjecture 384b:
  For any simple connected graph G on n > 2 vertices,
    2 * gamma_2(G) + |T(G)| <= 2 * n,
  where gamma_2(G) is the 2-domination number and
  T(G) = {t_G(v) : v in V(G)} is the set of distinct per-vertex triangle counts.

Checks:
  1. Exhaustive check of all connected graphs on 3 <= n <= 7 vertices (nx.graph_atlas_g()).
     Verifies Conjecture 384b and Theorems 1, 2, 4, and inspects tight example G7 (atlas #1189).
  2. Exhaustive structural check for |V_3| = 5 (all 34 graphs on 5 vertices) and
     |V_3| = 6 (all 156 graphs on 6 vertices) with V_2-triangle attachments.
  3. Randomized search on 8 <= n <= 12.
"""

import itertools
import random
import networkx as nx


def triangle_counts(G):
    """Return dict of per-vertex triangle counts t_G(v) for v in G.nodes()."""
    nodes = list(G.nodes())
    adj = {u: set(G.neighbors(u)) for u in nodes}
    counts = {}
    for u in nodes:
        nbrs = list(adj[u])
        c = 0
        for i in range(len(nbrs)):
            ui = nbrs[i]
            for j in range(i + 1, len(nbrs)):
                if nbrs[j] in adj[ui]:
                    c += 1
        counts[u] = c
    return counts


def exact_gamma2(G):
    """Exact 2-domination number gamma_2(G) via recursive branch-and-bound."""
    nodes = list(G.nodes())
    n = len(nodes)
    idx = {v: i for i, v in enumerate(nodes)}
    adj = [0] * n
    deg = [0] * n
    for u, v in G.edges():
        iu, iv = idx[u], idx[v]
        adj[iu] |= (1 << iv)
        adj[iv] |= (1 << iu)
        deg[iu] += 1
        deg[iv] += 1

    # Vertices of degree <= 1 must be in every 2-dominating set
    forced = 0
    for i in range(n):
        if deg[i] <= 1:
            forced |= (1 << i)

    best = [n]

    def dfs(in_d, out_d, pos):
        cur_size = in_d.bit_count()
        if cur_size >= best[0]:
            return
        # Propagate forced vertices: any vertex not in_d and not out_d whose
        # remaining possible neighbors in (all \ out_d) < 2? No, any vertex in out_d
        # must have >= 2 neighbors in in_d; if (adj[v] & ~out_d) has < 2 bits, impossible;
        # if (adj[v] & ~out_d) has == 2 bits, all its non-out_d neighbors are forced into in_d!
        changed = True
        while changed:
            changed = False
            for v in range(n):
                if (out_d >> v) & 1:
                    avail = adj[v] & ~out_d
                    if avail.bit_count() < 2:
                        return
                    if avail.bit_count() == 2:
                        add = avail & ~in_d
                        if add:
                            in_d |= add
                            changed = True
        cur_size = in_d.bit_count()
        if cur_size >= best[0]:
            return
        # Find next undecided vertex
        decided = in_d | out_d
        while pos < n and ((decided >> pos) & 1):
            pos += 1
        if pos == n:
            # Verify 2-domination
            for v in range(n):
                if not ((in_d >> v) & 1):
                    if (adj[v] & in_d).bit_count() < 2:
                        return
            best[0] = cur_size
            return
        # Branch: try putting pos in out_d first (smaller D), then in_d
        if (adj[pos] & ~out_d).bit_count() >= 2:
            dfs(in_d, out_d | (1 << pos), pos + 1)
        dfs(in_d | (1 << pos), out_d, pos + 1)

    dfs(forced, 0, 0)
    return best[0]


def check_graph_atlas():
    atlas = nx.graph_atlas_g()
    total = 0
    max_excess = -10**9
    tight_examples = []

    for gid, G in enumerate(atlas):
        n = G.number_of_nodes()
        if n < 3 or n > 7 or not nx.is_connected(G):
            continue
        total += 1
        tcounts = triangle_counts(G)
        T = set(tcounts.values())
        g2 = exact_gamma2(G)
        V3 = [v for v in G.nodes() if G.degree(v) >= 3]
        v3_cnt = len(V3)
        low_T = sum(1 for x in T if x <= 1)

        excess = 2 * g2 + len(T) - 2 * n
        assert excess <= 0, f"Counterexample at atlas #{gid}: 2*{g2} + {len(T)} > 2*{n}"
        if excess > max_excess:
            max_excess = excess
        if excess >= -1 and n == 7 and len(T) == 7:
            tight_examples.append((gid, n, g2, sorted(tcounts.values()), sorted(G.degree(v) for v in G.nodes())))

        assert 2 * g2 <= 2 * n - v3_cnt, f"Theorem 1 failed at atlas #{gid}"
        if v3_cnt % 2 == 1:
            assert 2 * g2 <= 2 * n - v3_cnt - 1, f"Theorem 1 (odd) failed at atlas #{gid}"
        assert len(T) <= low_T + v3_cnt, f"Theorem 2 failed at atlas #{gid}"
        for u in V3:
            n2_u = sum(1 for w in G.neighbors(u) if G.degree(w) == 2)
            assert 2 * g2 <= 2 * n - (v3_cnt - 1 + n2_u), f"Theorem 4 failed at atlas #{gid}, u={u}"

    print(f"[PASS] Graph Atlas (3 <= n <= 7): {total} connected graphs checked; 0 counterexamples (max 2*gamma_2 + |T| - 2n = {max_excess}).")
    for gid, n, g2, tvals, degs in tight_examples:
        print(f"       Boundary example atlas #{gid}: n={n}, gamma_2={g2}, degs={degs}, tris={tvals}, 2*gamma_2+|T|={2*g2+len(set(tvals))} <= {2*n}")


def check_v3_cores(k):
    assert k in (5, 6)
    cores = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == k]
    checked = 0
    hard_checked = 0
    for H in cores:
        t_H = triangle_counts(H)
        nodes = list(H.nodes())
        for c2_tuple in itertools.product((0, 1, 2), repeat=k):
            checked += 1
            t_V3 = {t_H[nodes[i]] + c2_tuple[i] for i in range(k)}
            T_upper = 2 + len(t_V3)
            m_max = max(c2_tuple)
            saving = max(k + (k % 2), k - 1 + m_max)
            if T_upper > saving:
                hard_checked += 1
                G = H.copy()
                nxt = k
                for i in range(k):
                    u = nodes[i]
                    for _ in range(c2_tuple[i]):
                        a, b = nxt, nxt + 1
                        nxt += 2
                        G.add_edges_from([(u, a), (u, b), (a, b)])
                for u in nodes:
                    while G.degree(u) < 3:
                        G.add_edge(u, nxt)
                        nxt += 1
                if not nx.is_connected(G):
                    comps = list(nx.connected_components(G))
                    for ci in range(len(comps) - 1):
                        u1 = next(v for v in comps[ci] if v in nodes)
                        u2 = next(v for v in comps[ci + 1] if v in nodes)
                        G.add_edges_from([(u1, nxt), (u2, nxt)])
                        nxt += 1
                g2 = exact_gamma2(G)
                t_real = triangle_counts(G)
                n_real = G.number_of_nodes()
                assert 2 * g2 + len(set(t_real.values())) <= 2 * n_real, (
                    f"Violation on k={k} core: 2*{g2} + {len(set(t_real.values()))} > 2*{n_real}"
                )
    print(f"[PASS] Exhaustive |V_3| = {k} core-and-attachment check: {len(cores)} cores, {checked} configs ({hard_checked} exact branch-and-bound); 0 violations.")


def check_randomized(seed=42):
    rng = random.Random(seed)
    total = 0
    max_excess = -10**9
    for n in range(8, 13):
        for _ in range(150):
            p = rng.uniform(0.25, 0.75)
            G = nx.erdos_renyi_graph(n, p, seed=rng.randint(0, 10**9))
            if not nx.is_connected(G):
                continue
            total += 1
            tcounts = triangle_counts(G)
            T = set(tcounts.values())
            g2 = exact_gamma2(G)
            excess = 2 * g2 + len(T) - 2 * n
            assert excess <= 0, f"Random counterexample at n={n}: 2*{g2} + {len(T)} > 2*{n}"
            if excess > max_excess:
                max_excess = excess
    print(f"[PASS] Randomized connected graphs (8 <= n <= 12): {total} graphs checked; 0 counterexamples (max 2*gamma_2 + |T| - 2n = {max_excess}).")


if __name__ == "__main__":
    print("=== Verifying Partial Progress on WOWII Conjecture 384b ===")
    check_graph_atlas()
    check_v3_cores(5)
    check_v3_cores(6)
    check_randomized()
    print("=== ALL VERIFICATION CHECKS PASSED ===")
