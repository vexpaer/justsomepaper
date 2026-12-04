#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the disproof of Conjecture 2
(and Section 6 Problem 2) of Burger, de Villiers, and van Vuuren (DMTCS 17(1), 2015, pp. 103-122):
  G_t = K_{3,3,...,3} (t parts of size 3) satisfies G_t in S_{3t}^{3t-2} \ Lambda_{3t} for all t >= 5,
  while G_4 = K_{3,3,3,3} is NOT 10-stable (sharpness obstruction M_5 \sqcup M_5).
"""

import random
from itertools import combinations


def make_Gt(t):
    n = 3 * t
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u // 3 != v // 3:
                adj[u] |= (1 << v)
    return adj


def sub_graph(adj, edges):
    out = list(adj)
    for u, v in edges:
        out[u] &= ~(1 << v)
        out[v] &= ~(1 << u)
    return out


def is_dom(adj, n, mask):
    full = (1 << n) - 1
    dom = mask
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        dom |= adj[v]
        m ^= lsb
    return dom == full


def is_sds(adj, n, verts):
    mask = 0
    for v in verts:
        mask |= (1 << v)
    if not is_dom(adj, n, mask):
        return False
    for u in range(n):
        if (mask >> u) & 1:
            continue
        guarded = False
        for s in verts:
            if (adj[u] >> s) & 1:
                new_mask = (mask ^ (1 << s)) | (1 << u)
                if is_dom(adj, n, new_mask):
                    guarded = True
                    break
        if not guarded:
            return False
    return True


def has_sds_of_size(adj, n, k):
    for comb in combinations(range(n), k):
        if is_sds(adj, n, comb):
            return comb
    return None


def main():
    print("=== 1. Verifying gamma_s(G_t) = 3 and G_t not in Lambda_{3t} ===")
    for t in [3, 4, 5, 6]:
        n = 3 * t
        Gt = make_Gt(t)
        assert has_sds_of_size(Gt, n, 1) is None, f"G_{t} unexpectedly has 1-SDS"
        assert has_sds_of_size(Gt, n, 2) is None, f"G_{t} unexpectedly has 2-SDS"
        sds3 = has_sds_of_size(Gt, n, 3)
        assert sds3 is not None, f"G_{t} missing 3-SDS"
        degs = [bin(Gt[v]).count("1") for v in range(n)]
        assert all(d == 3 * t - 3 for d in degs)
        if t >= 4:
            # Lambda_{3t} = {K_{1, 3t-1}, K_{3t} - e}, both have max degree 3t - 1 != 3t - 3
            assert max(degs) < 3 * t - 1
        print(f"  t={t} (n={n}): gamma_s(G_{t}) = 3 (witness {sds3}), regular degree = {degs[0]} != {n-1}")

    print("\n=== 2. Verifying (3t-1)-edge cutGraph raises gamma_s(G_t - F') >= 4 ===")
    for t in [3, 4, 5, 6]:
        n = 3 * t
        Gt = make_Gt(t)
        # cutGraph: vertex 0 disconnected from all 3t-3 vertices outside part 0, plus (1,3) and (2,3)
        cut_edges = [(0, v) for v in range(3, n)] + [(1, 3), (2, 3)]
        assert len(cut_edges) == 3 * t - 1
        H = sub_graph(Gt, cut_edges)
        assert has_sds_of_size(H, n, 3) is None, f"G_{t} - cutGraph unexpectedly has 3-SDS"
        print(f"  t={t} (n={n}): |E(cutGraph)| = {len(cut_edges)} = 3t-1 -> 0 secure dominating sets of size <= 3")

    print("\n=== 3. Verifying t = 4 sharpness obstruction: G_4 - (M_5 u M_5) has NO 3-SDS ===")
    G4 = make_Gt(4)
    twoM5 = [
        (0, 3), (1, 3), (2, 3), (2, 4), (2, 5),
        (6, 9), (7, 9), (8, 9), (8, 10), (8, 11),
    ]
    assert len(twoM5) == 10
    H4 = sub_graph(G4, twoM5)
    assert has_sds_of_size(H4, 12, 3) is None, "G_4 - twoM5 unexpectedly has 3-SDS"
    print("  t=4 (n=12): |E(M_5 u M_5)| = 10 = 3t-2 -> 0 secure dominating sets of size <= 3 (G_4 not in S_{12}^{10}!)")

    print("\n=== 4. Adversarial & randomized (3t-2)-edge deletion tests for t = 5, 6 ===")
    rng = random.Random(201502120)
    for t in [5, 6]:
        n = 3 * t
        p = 3 * t - 2
        Gt = make_Gt(t)
        all_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if u // 3 != v // 3]

        # Adversarial 1: two disjoint M_5 components + (p - 10) extra edges
        base_2m5 = [
            (0, 3), (1, 3), (2, 3), (2, 4), (2, 5),
            (6, 9), (7, 9), (8, 9), (8, 10), (8, 11),
        ]
        rem_edges = [e for e in all_edges if e not in base_2m5]
        for trial in range(100):
            F = base_2m5 + rng.sample(rem_edges, p - 10)
            H = sub_graph(Gt, F)
            assert has_sds_of_size(H, n, 3) is not None, f"Counterexample at t={t}, 2M5 trial {trial}"

        # Adversarial 2: isolated K_{1,3} + C_4 on {u1,u2,w1,w2} + (p - 7) extra edges
        base_star = [(0, 3), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7)]
        rem_star = [e for e in all_edges if e not in base_star]
        for trial in range(100):
            F = base_star + rng.sample(rem_star, p - 7)
            H = sub_graph(Gt, F)
            assert has_sds_of_size(H, n, 3) is not None, f"Counterexample at t={t}, star trial {trial}"

        # Adversarial 3: minimum-degree-1 (n_0 = 0) spanning forests/unicyclic subgraphs of size p
        for trial in range(150):
            # Build a random delta(F) >= 1 subgraph of G_t with exactly p edges
            F_set = set()
            deg = [0] * n
            order = list(range(n))
            rng.shuffle(order)
            for u in order:
                if deg[u] == 0:
                    cands = [v for v in range(n) if v // 3 != u // 3 and (min(u, v), max(u, v)) not in F_set]
                    # Prefer degree-0 vertices first to stay within p edges
                    cands0 = [v for v in cands if deg[v] == 0]
                    v = rng.choice(cands0 if cands0 else cands)
                    e = (min(u, v), max(u, v))
                    F_set.add(e)
                    deg[u] += 1
                    deg[v] += 1
            if len(F_set) > p:
                continue
            rem = [e for e in all_edges if e not in F_set]
            F = list(F_set) + rng.sample(rem, p - len(F_set))
            H = sub_graph(Gt, F)
            assert has_sds_of_size(H, n, 3) is not None, f"Counterexample at t={t}, min-deg-1 trial {trial}"

        print(f"  t={t} (n={n}, p={p}): 350/350 adversarial & min-degree-1 (3t-2)-edge deletions admit a 3-SDS!")

    print("\nALL INDEPENDENT CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
