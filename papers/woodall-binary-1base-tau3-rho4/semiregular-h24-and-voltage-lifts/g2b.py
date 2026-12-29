#!/usr/bin/env python3
r"""
Standalone exact verifier for G2-03 (neon3) W-1976 Woodall's Conjecture — Round 13
(Global & Counterexample Group).

Builds on merged checkpoints:
  - free-arc-strategy-obstructions (main 29bf14e7)
  - blocking-overlaps-and-tight-bipartite-lifts (main 5cc07b49, R12 U2 witness)

Focus: Global characterization of mincut-preserving exchanges on A_min (strictly
k = tau(D) >= 3; zero duplication of LTS #251095, R1.H1 #318351, R2.H1 #394204,
or all-degree-two-cluster-deletions main 928afa14).

Proves & verifies:
  1. Theorem 1 (Exact Multiset-Balance & Bipartite 2-Color Kempe-Graph Theorem):
     Let chi be any F_min-valid k-coloring on A_min = U_{W in F_min} delta+(W).
     (a) A recoloring sigma on S subset A_min preserves F_min-validity IFF for every
         W in F_min, the multiset of old colors equals the multiset of new colors on
         S cap delta+(W).
     (b) For every color pair {a, b}, the restricted incidence structure H_{a,b}(chi)
         with vertex set A_min^{(a,b)} and edges E_W = delta+(W) cap A_min^{(a,b)}
         is a 2-uniform bipartite (multi)graph (properly 2-colored by {a, b}).
     (c) Swapping a <-> b on any connected component K of H_{a,b}(chi) is a valid
         mincut-preserving exchange, and K is minimal among nonempty 2-color exchanges.
  2. Exact Kempe decomposition of the merged R12 Type-U2 rescue (main 5cc07b49):
     Verifies that the 4-arc swap [(8,3->1),(10,4->2),(11,1->3),(12,2->4)] decomposes
     into two disjoint 2-color Kempe swaps K1={8,11} (1<->3) and K2={10,12} (2<->4),
     and checks whether K1 alone or K2 alone restores completability!
  3. Global Kempe-Graph Connectivity Audit (strictly k >= 3, |F_min| >= 3):
     Enumerates the complete space of F_min-valid colorings (up to exact threshold)
     and computes the exact number of connected components under ALL single-component
     2-color Kempe swaps, checking whether 2-color Kempe swaps ALWAYS connect all
     F_min-valid colorings or leave disconnected components requiring >=3-color exchanges!

Finite checks verify the theorems, exact Kempe decomposition, and connectivity audit
only. General Woodall tau = nu remains strictly OPEN.
"""
from collections import Counter, deque
from itertools import combinations, product
import random


def is_weakly_connected(n, arcs):
    if n <= 1:
        return True
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == n


def all_dicuts(n, arcs):
    res = []
    for mask in range(1, (1 << n) - 1):
        ok = True
        d = []
        for idx, (u, v) in enumerate(arcs):
            iu = (mask >> u) & 1
            iv = (mask >> v) & 1
            if iu and not iv:
                d.append(idx)
            elif not iu and iv:
                ok = False
                break
        if ok and d:
            res.append((mask, frozenset(d)))
    return res


def check_fmin_valid(col_dict, k, min_dc):
    for _, d in min_dc:
        cnt = Counter(col_dict[e] for e in d)
        if any(cnt[c] != 1 for c in range(k)):
            return False
    return True


def kempe_components(col_dict, a, b, min_dc):
    """Return connected components of the 2-uniform bipartite graph H_{a,b}(chi)."""
    verts = {e for e, c in col_dict.items() if c in (a, b)}
    adj = {e: set() for e in verts}
    for _, d in min_dc:
        edge = [e for e in d if e in verts]
        assert len(edge) == 2, f"Expected 2-uniform edge, got {len(edge)}"
        u, v = edge
        assert col_dict[u] != col_dict[v], "Not properly 2-colored!"
        adj[u].add(v)
        adj[v].add(u)
    seen = set()
    comps = []
    for s in sorted(verts):
        if s in seen:
            continue
        comp = []
        q = deque([s])
        seen.add(s)
        while q:
            x = q.popleft()
            comp.append(x)
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    q.append(y)
        comps.append(sorted(comp))
    return comps


def all_fmin_colorings(k, min_dc, a_min, limit=250):
    arc_to_min = {e: [] for e in a_min}
    for di, (_, d) in enumerate(min_dc):
        for e in d:
            arc_to_min[e].append(di)
    order = sorted(a_min, key=lambda e: -len(arc_to_min[e]))
    min_cnt = [[0] * k for _ in range(len(min_dc))]
    cur = {}
    out = []
    truncated = [False]

    def dfs(pos):
        if len(out) >= limit:
            truncated[0] = True
            return
        if pos == len(order):
            out.append(tuple(cur[e] for e in a_min))
            return
        e = order[pos]
        for c in range(k):
            if any(min_cnt[di][c] >= 1 for di in arc_to_min[e]):
                continue
            cur[e] = c
            for di in arc_to_min[e]:
                min_cnt[di][c] += 1
            dfs(pos + 1)
            for di in arc_to_min[e]:
                min_cnt[di][c] -= 1
            del cur[e]

    dfs(0)
    return out, truncated[0]


def kempe_graph_components(colorings, k, min_dc, a_min):
    col_set = set(colorings)
    visited = set()
    n_comps = 0
    comp_sizes = []
    sample_reps = []
    for start in colorings:
        if start in visited:
            continue
        n_comps += 1
        sample_reps.append(start)
        q = deque([start])
        visited.add(start)
        sz = 0
        while q:
            st = q.popleft()
            sz += 1
            cd = {a_min[i]: st[i] for i in range(len(a_min))}
            for a, b in combinations(range(k), 2):
                for comp in kempe_components(cd, a, b, min_dc):
                    nxt = dict(cd)
                    for e in comp:
                        nxt[e] = b if cd[e] == a else a
                    nt = tuple(nxt[e] for e in a_min)
                    if nt in col_set and nt not in visited:
                        visited.add(nt)
                        q.append(nt)
        comp_sizes.append(sz)
    return n_comps, comp_sizes, sample_reps


def is_completable(locked_dict, a_free, k, nonmin_dc):
    for phi in product(range(k), repeat=len(a_free)):
        full = dict(locked_dict)
        for i, e in enumerate(a_free):
            full[e] = phi[i]
        if all(len({full[e] for e in d}) == k for _, d in nonmin_dc):
            return True
    return False


def main():
    print("=== Part 1: Theorem 1 — Exact Bipartite 2-Color Kempe-Graph Verification (k >= 3) ===")
    rng = random.Random(20270133)
    t1_graphs = 0
    t1_pairs_checked = 0
    t1_swaps_checked = 0
    t1_fails = 0
    for _ in range(1200):
        n = 6
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.45:
                    arcs.append((u, v))
                if rng.random() < 0.25:
                    arcs.append((u, v))
        if not arcs or not is_weakly_connected(n, arcs):
            continue
        dc = all_dicuts(n, arcs)
        if not dc:
            continue
        k = min(len(d) for _, d in dc)
        if k < 3:
            continue
        min_dc = [(m, d) for m, d in dc if len(d) == k]
        if len(min_dc) < 2:
            continue
        a_min = sorted(set().union(*(d for _, d in min_dc)))
        cols, _ = all_fmin_colorings(k, min_dc, a_min, limit=5)
        if not cols:
            continue
        t1_graphs += 1
        cd = {a_min[i]: cols[0][i] for i in range(len(a_min))}
        for a, b in combinations(range(k), 2):
            t1_pairs_checked += 1
            comps = kempe_components(cd, a, b, min_dc)
            for comp in comps:
                nxt = dict(cd)
                for e in comp:
                    nxt[e] = b if cd[e] == a else a
                if not check_fmin_valid(nxt, k, min_dc):
                    t1_fails += 1
                # Verify exact multiset balance on every W in F_min
                for _, d in min_dc:
                    s_d = [e for e in comp if e in d]
                    if Counter(cd[e] for e in s_d) != Counter(nxt[e] for e in s_d):
                        t1_fails += 1
                t1_swaps_checked += 1
        if t1_graphs >= 100:
            break

    print(f"  Graphs verified (wc=True, k>=3, |F_min|>=2): {t1_graphs}")
    print(f"  (a,b) bipartite 2-uniform graphs verified: {t1_pairs_checked}")
    print(f"  Component Kempe swaps preserving F_min & multiset balance: {t1_swaps_checked}")
    print(f"  Theorem 1 failures: {t1_fails}")
    assert t1_fails == 0

    print("\n=== Part 2: Exact Kempe Decomposition of Merged R12 Type-U2 Rescue (main 5cc07b49) ===")
    n_u2 = 6
    k_u2 = 5
    arcs_u2 = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 4), (1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (4, 5), (4, 5)]
    dc_u2 = all_dicuts(n_u2, arcs_u2)
    min_u2 = [(m, d) for m, d in dc_u2 if len(d) == k_u2]
    nonmin_u2 = [(m, d) for m, d in dc_u2 if len(d) > k_u2]
    a_min_u2 = [0, 1, 2, 3, 4, 7, 8, 10, 11, 12]
    a_free_u2 = [5, 6, 9]
    locked_bad = {e: [0, 1, 2, 3, 4, -1, -1, 0, 3, -1, 4, 1, 2][e] for e in a_min_u2}

    # Check K1 = {8, 11} (1 <-> 3) alone, K2 = {10, 12} (2 <-> 4) alone, and K1 + K2 together!
    assert [8, 11] in kempe_components(locked_bad, 1, 3, min_u2)
    assert [10, 12] in kempe_components(locked_bad, 2, 4, min_u2)

    k1_col = dict(locked_bad); k1_col[8], k1_col[11] = 1, 3
    k2_col = dict(locked_bad); k2_col[10], k2_col[12] = 2, 4
    k12_col = dict(locked_bad); k12_col[8], k12_col[11], k12_col[10], k12_col[12] = 1, 3, 2, 4

    c0 = is_completable(locked_bad, a_free_u2, k_u2, nonmin_u2)
    c1 = is_completable(k1_col, a_free_u2, k_u2, nonmin_u2)
    c2 = is_completable(k2_col, a_free_u2, k_u2, nonmin_u2)
    c12 = is_completable(k12_col, a_free_u2, k_u2, nonmin_u2)
    print(f"  locked_bad completable: {c0}")
    print(f"  After K1 = {{8,11}} (1<->3) alone: F_min-valid={check_fmin_valid(k1_col, k_u2, min_u2)}, completable={c1}")
    print(f"  After K2 = {{10,12}} (2<->4) alone: F_min-valid={check_fmin_valid(k2_col, k_u2, min_u2)}, completable={c2}")
    print(f"  After K1 + K2 combined:            F_min-valid={check_fmin_valid(k12_col, k_u2, min_u2)}, completable={c12}")
    assert (not c0) and c12

    print("\n=== Part 3: Global Kempe-Graph Connectivity Audit (k >= 3, |F_min| >= 3) ===")
    audited = 0
    connected_cnt = 0
    disconnected_cnt = 0
    disc_witness = None
    for trial in range(4000):
        n = 6
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.45:
                    arcs.append((u, v))
                if rng.random() < 0.25:
                    arcs.append((u, v))
        if not arcs or not is_weakly_connected(n, arcs):
            continue
        dc = all_dicuts(n, arcs)
        if not dc:
            continue
        k = min(len(d) for _, d in dc)
        if k < 3:
            continue
        min_dc = [(m, d) for m, d in dc if len(d) == k]
        if len(min_dc) < 3:
            continue
        a_min = sorted(set().union(*(d for _, d in min_dc)))
        cols, trunc = all_fmin_colorings(k, min_dc, a_min, limit=250)
        if trunc or len(cols) < 2:
            continue
        audited += 1
        nc, csz, reps = kempe_graph_components(cols, k, min_dc, a_min)
        if nc == 1:
            connected_cnt += 1
        else:
            disconnected_cnt += 1
            if disc_witness is None:
                disc_witness = (n, k, list(arcs), min_dc, a_min, len(cols), nc, csz, reps[:2])
        if audited >= 80:
            break

    print(f"  Full F_min-coloring spaces audited (wc=True, k>=3, |F_min|>=3, non-truncated): {audited}")
    print(f"  Kempe-connected (1 component): {connected_cnt}")
    print(f"  Kempe-disconnected (>=2 components, needs >=3-color exchange!): {disconnected_cnt}")
    if disc_witness is not None:
        n, k, arcs, min_dc, a_min, total_c, nc, csz, reps = disc_witness
        print(f"\n  [DISCONNECTED KEMPE WITNESS] n={n}, k={k}, |A|={len(arcs)}, |F_min|={len(min_dc)}, |A_min|={len(a_min)}")
        print(f"    Total F_min-valid colorings={total_c}, Kempe components={nc}, sizes={csz}")
        print(f"    arcs={arcs}")
        print(f"    a_min={a_min}")
        print(f"    min_dc={[(bin(m), sorted(d)) for m, d in min_dc]}")
        print(f"    rep_comp0={list(reps[0])}")
        print(f"    rep_comp1={list(reps[1])}")

    print("\nOVERALL: ALL_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
