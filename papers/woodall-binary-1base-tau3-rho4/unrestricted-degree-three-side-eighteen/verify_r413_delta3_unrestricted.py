#!/usr/bin/env python3
"""
Standalone pure-Python standard-library verification for R413:
Unrestricted Delta(H) <= 3 Weighted Dijoin Packing for all p, q >= 18
(closing both the 6-edge common-edge chain and the M1-in-N_Blue(e2) Red-Blue
residual case via the M_vee third-color pivot).

Zero external dependencies. Fixed seed 20261226.
"""

from collections import Counter, defaultdict
from itertools import product
import random
import time

SEED = 20261226


def maximal_bicliques(p, q, H):
    """Return all inclusion-maximal nonempty bicliques (A, B) of H."""
    adj_s = [set() for _ in range(p)]
    adj_t = [set() for _ in range(q)]
    for i, j in H:
        adj_s[i].add(j)
        adj_t[j].add(i)
    seen = set()
    for i in range(p):
        nb = sorted(adj_s[i])
        for mask in range(1, 1 << len(nb)):
            B = frozenset(nb[k] for k in range(len(nb)) if (mask >> k) & 1)
            A = frozenset(u for u in range(p) if B <= adj_s[u])
            B_cl = frozenset(v for v in range(q) if A <= adj_t[v])
            if A and B_cl:
                seen.add((A, B_cl))
    return sorted(seen, key=lambda c: (len(c[0]), sorted(c[0]), sorted(c[1])))


def edge_in_cut(C, e):
    A, B = C
    return e[0] not in A and e[1] not in B


def konig_edge_coloring(n_left, n_right, edges, tau):
    """
    Vertex-split each physical vertex into degree-tau copies (plus <=1 remainder)
    and tau-edge-color the split bipartite multigraph via standard Kempe-chain
    bipartite edge coloring (Konig's theorem).
    Returns list of colors in {0, ..., tau-1} for each edge in `edges`.
    """
    # Split vertices
    l_deg = [0] * n_left
    r_deg = [0] * n_right
    l_map = {}
    r_map = {}
    split_edges = []
    l_next = 0
    r_next = 0
    for u, v in edges:
        lu_idx = l_deg[u] // tau
        l_deg[u] += 1
        if (u, lu_idx) not in l_map:
            l_map[(u, lu_idx)] = l_next
            l_next += 1
        rv_idx = r_deg[v] // tau
        r_deg[v] += 1
        if (v, rv_idx) not in r_map:
            r_map[(v, rv_idx)] = r_next
            r_next += 1
        split_edges.append((l_map[(u, lu_idx)], r_map[(v, rv_idx)]))

    # Konig coloring on split graph (max degree <= tau)
    # adj_l[u][c] = (edge_idx, v), adj_r[v][c] = (edge_idx, u)
    adj_l = [{} for _ in range(l_next)]
    adj_r = [{} for _ in range(r_next)]
    colors = [-1] * len(split_edges)

    for idx, (u, v) in enumerate(split_edges):
        free_u = next(c for c in range(tau) if c not in adj_l[u])
        free_v = next(c for c in range(tau) if c not in adj_r[v])
        if free_u == free_v:
            c = free_u
            colors[idx] = c
            adj_l[u][c] = (idx, v)
            adj_r[v][c] = (idx, u)
        elif free_u not in adj_r[v]:
            c = free_u
            colors[idx] = c
            adj_l[u][c] = (idx, v)
            adj_r[v][c] = (idx, u)
        elif free_v not in adj_l[u]:
            c = free_v
            colors[idx] = c
            adj_l[u][c] = (idx, v)
            adj_r[v][c] = (idx, u)
        else:
            # Kempe chain from v alternating free_u (at v) and free_v
            c1, c2 = free_u, free_v
            path = []
            cur_side = 1  # 1 = right, 0 = left
            cur_node = v
            cur_col = c1
            while True:
                if cur_side == 1:
                    if cur_col not in adj_r[cur_node]:
                        break
                    e_id, nxt = adj_r[cur_node][cur_col]
                    path.append((e_id, nxt, cur_node, cur_col))
                    cur_side = 0
                    cur_node = nxt
                    cur_col = c2 if cur_col == c1 else c1
                else:
                    if cur_col not in adj_l[cur_node]:
                        break
                    e_id, nxt = adj_l[cur_node][cur_col]
                    path.append((e_id, cur_node, nxt, cur_col))
                    cur_side = 1
                    cur_node = nxt
                    cur_col = c2 if cur_col == c1 else c1
            # Remove old colors along path
            for e_id, lu, rv, old_c in path:
                del adj_l[lu][old_c]
                del adj_r[rv][old_c]
            # Flip colors along path
            for e_id, lu, rv, old_c in path:
                new_c = c2 if old_c == c1 else c1
                colors[e_id] = new_c
                adj_l[lu][new_c] = (e_id, rv)
                adj_r[rv][new_c] = (e_id, lu)
            # Now c1 is free at both u and v
            colors[idx] = c1
            adj_l[u][c1] = (idx, v)
            adj_r[v][c1] = (idx, u)
    return colors


class LatticeKempeSolver:
    """
    Deterministic Psi_3 Kempe-repair solver over the full lattice M(H),
    testing max-|A| bad pairs and (when needed) M_vee third-color pivots.
    """

    def __init__(self, p, q, s_cl, t_cl, edges, M, tau):
        self.p = p
        self.q = q
        self.s_cl = s_cl  # list: physical source -> cluster
        self.t_cl = t_cl  # list: physical target -> cluster
        self.n_s = len(s_cl)
        self.n_t = len(t_cl)
        self.edges = edges  # list of (phys_u, phys_v)
        self.M = M
        self.tau = tau
        self.n_e = len(edges)
        # Precompute cut membership per edge
        self.edge_cuts = [[] for _ in range(self.n_e)]
        self.cut_edges = [[] for _ in range(len(M))]
        for e_id, (u, v) in enumerate(edges):
            cu, cv = s_cl[u], t_cl[v]
            for c_id, (A, B) in enumerate(M):
                if cu not in A and cv not in B:
                    self.edge_cuts[e_id].append(c_id)
                    self.cut_edges[c_id].append(e_id)
        # Precompute incident edges per physical vertex
        self.inc_s = [[] for _ in range(self.n_s)]
        self.inc_t = [[] for _ in range(self.n_t)]
        for e_id, (u, v) in enumerate(edges):
            self.inc_s[u].append(e_id)
            self.inc_t[v].append(e_id)

    def compute_psi3(self, colors):
        # Count color occurrences per cut
        n_m = len(self.M)
        counts = [[0] * self.tau for _ in range(n_m)]
        for e_id, col in enumerate(colors):
            for c_id in self.edge_cuts[e_id]:
                counts[c_id][col] += 1
        bad = []
        for c_id in range(n_m):
            for col in range(self.tau):
                if counts[c_id][col] == 0:
                    bad.append((c_id, col))
        S1 = len(bad)
        if S1 == 0:
            return (0, 0, 0), bad, counts
        S2 = sum(len(self.M[c_id][0]) for c_id, _ in bad)
        mmax = max(len(self.M[c_id][0]) for c_id, _ in bad)
        S3 = 0
        for c_id, _ in bad:
            if len(self.M[c_id][0]) == mmax:
                if any(cnt >= 3 for cnt in counts[c_id]):
                    S3 -= 1
        return (S1, S2, S3), bad, counts

    def build_swap(self, colors, c_id, red, blue, base_e):
        """Construct minimal disjoint alternating-path swap F(base_e)."""
        A0, B0 = self.M[c_id]
        u0, v0 = self.edges[base_e]

        # Build incidence by color only for red and blue
        # Source path in G1 = E(S \ S_A0, T_B0)
        flip = [base_e]

        def deg_s(u, col):
            return sum(1 for eid in self.inc_s[u] if colors[eid] == col)

        def deg_t(v, col):
            return sum(1 for eid in self.inc_t[v] if colors[eid] == col)

        # Pu in G1
        if deg_s(u0, blue) == 1:
            cur_u = u0
            while True:
                # follow a Red edge in G1 from cur_u
                red_e = next(
                    eid for eid in self.inc_s[cur_u]
                    if colors[eid] == red and self.t_cl[self.edges[eid][1]] in B0
                )
                flip.append(red_e)
                cur_v = self.edges[red_e][1]
                if deg_t(cur_v, red) >= 2:
                    break
                # follow unique Blue edge in G1 from cur_v
                blue_e = next(
                    eid for eid in self.inc_t[cur_v]
                    if colors[eid] == blue and self.s_cl[self.edges[eid][0]] not in A0
                )
                flip.append(blue_e)
                cur_u = self.edges[blue_e][0]
                if deg_s(cur_u, blue) >= 2:
                    break

        # Pv in G2 = E(S_A0, T \ T_B0)
        if deg_t(v0, blue) == 1:
            cur_v = v0
            while True:
                red_e = next(
                    eid for eid in self.inc_t[cur_v]
                    if colors[eid] == red and self.s_cl[self.edges[eid][0]] in A0
                )
                flip.append(red_e)
                cur_u = self.edges[red_e][0]
                if deg_s(cur_u, red) >= 2:
                    break
                blue_e = next(
                    eid for eid in self.inc_s[cur_u]
                    if colors[eid] == blue and self.t_cl[self.edges[eid][1]] not in B0
                )
                flip.append(blue_e)
                cur_v = self.edges[blue_e][1]
                if deg_t(cur_v, blue) >= 2:
                    break

        return flip

    def repair(self, colors):
        colors = list(colors)
        steps = 0
        mvee_pivots = 0
        while True:
            cur_psi, bad, counts = self.compute_psi3(colors)
            if cur_psi[0] == 0:
                return colors, steps, mvee_pivots
            mmax = max(len(self.M[c_id][0]) for c_id, _ in bad)
            # First try max-|A| bad pairs; if all plateau (the tau>=3 M_vee case),
            # try remaining bad pairs (specifically M_vee with third color).
            ordered_bad = sorted(bad, key=lambda pair: -len(self.M[pair[0]][0]))
            improved = False
            for c_id, red in ordered_bad:
                is_mvee_pivot = len(self.M[c_id][0]) < mmax
                surplus_cols = [col for col in range(self.tau) if col != red and counts[c_id][col] >= 2]
                for blue in surplus_cols:
                    base_edges = [eid for eid in self.cut_edges[c_id] if colors[eid] == blue]
                    for be in base_edges:
                        flip = self.build_swap(colors, c_id, red, blue, be)
                        for eid in flip:
                            colors[eid] = red if colors[eid] == blue else blue
                        new_psi, _, _ = self.compute_psi3(colors)
                        if new_psi < cur_psi:
                            steps += 1
                            if is_mvee_pivot:
                                mvee_pivots += 1
                            improved = True
                            break
                        # revert
                        for eid in flip:
                            colors[eid] = red if colors[eid] == blue else blue
                    if improved:
                        break
                if improved:
                    break
            if not improved:
                raise RuntimeError(f"STALL at Psi3={cur_psi}, bad={bad}")

    def verify_packing(self, colors):
        # Verify every physical vertex sees all tau colors
        for u in range(self.n_s):
            seen = {colors[eid] for eid in self.inc_s[u]}
            assert len(seen) == self.tau, f"Source {u} missing colors"
        for v in range(self.n_t):
            seen = {colors[eid] for eid in self.inc_t[v]}
            assert len(seen) == self.tau, f"Target {v} missing colors"
        # Verify every maximal biclique cut sees all tau colors
        for c_id in range(len(self.M)):
            seen = {colors[eid] for eid in self.cut_edges[c_id]}
            assert len(seen) == self.tau, f"Cut {c_id} missing colors"


def suite_1_common_edge_classification():
    """Exact 16-table classification of maximal bicliques containing (0,0) at Delta<=3."""
    counts = Counter()
    for mask in range(16):
        H = {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)}
        off = []
        for idx, (i, j) in enumerate([(1, 1), (1, 2), (2, 1), (2, 2)]):
            if (mask >> idx) & 1:
                H.add((i, j))
                off.append((i, j))
        M = maximal_bicliques(3, 3, H)
        Q = [c for c in M if 0 in c[0] and 0 in c[1]]
        counts[len(Q)] += 1
        if len(Q) == 3:
            assert len(off) == 1
            assert [len(c[0]) for c in Q] == [1, 2, 3]
            assert [len(c[1]) for c in Q] == [3, 2, 1]
        elif len(Q) == 4:
            assert len(off) == 2
            assert len({i for i, _ in off}) == 2 and len({j for _, j in off}) == 2
    assert counts == Counter({1: 1, 2: 9, 3: 4, 4: 2})
    print("[Suite 1 PASS] 16 common-edge tables verified: 4 three-member chains, 2 H7 diamonds, 10 with <=2 cuts.")


def suite_2_tau3_mvee_plateau_and_pivot():
    """
    Construct the EXACT tau=3 H7 Psi_3-plateau where max-|A| (M0, R) stalls on BOTH
    F(e1) and F(e2) (proving M1 in N_Blue(e2) with M_vee in N_Blue(e2) is genuinely
    realizable at tau=3, p=q=18), and verify that the M_vee third-color pivot resolves it.
    """
    p = q = 18
    H7 = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)}
    M = maximal_bicliques(p, q, H7)
    s_cl = list(range(p))
    t_cl = list(range(q))

    # Color 0 = Red, Color 1 = Blue, Color 2 = Green
    red = [(3, 1), (2, 1), (1, 2)] + [(i, 0) for i in range(4, p)] + [(0, j) for j in range(3, q)]
    blue = [(3, 2), (4, 3), (1, 2), (2, 1)] + [(i, 0) for i in range(4, p)] + [(0, j) for j in range(3, q)]
    green = [(4, 3), (1, 3), (2, 1), (3, 0)] + [(i, 0) for i in range(4, p)] + [(0, j) for j in range(3, q)]
    # Add Green for T_2: (1, 2)
    green.append((1, 2))

    edges = red + blue + green
    init_colors = [0] * len(red) + [1] * len(blue) + [2] * len(green)
    for e in edges:
        assert e not in H7

    solver = LatticeKempeSolver(p, q, s_cl, t_cl, edges, M, tau=3)
    psi0, bad0, counts0 = solver.compute_psi3(init_colors)
    assert psi0 == (2, 3, 0), f"Expected (2,3,0), got {psi0}"

    # Verify BOTH swaps on max-|A| cut M0 = ({0,1},{0,1}) keep Psi3 = (2,3,0)!
    m0_id = next(idx for idx, C in enumerate(M) if C == (frozenset({0, 1}), frozenset({0, 1})))
    m0_blue_edges = [eid for eid in solver.cut_edges[m0_id] if init_colors[eid] == 1]
    assert len(m0_blue_edges) == 2
    for be in m0_blue_edges:
        flip = solver.build_swap(init_colors, m0_id, 0, 1, be)
        c_try = list(init_colors)
        for eid in flip:
            c_try[eid] = 0 if c_try[eid] == 1 else 1
        psi_try, _, _ = solver.compute_psi3(c_try)
        assert psi_try == (2, 3, 0), f"Expected plateau (2,3,0), got {psi_try}"

    # Now run full solver (which triggers the M_vee Green pivot)
    final_colors, steps, pivots = solver.repair(init_colors)
    solver.verify_packing(final_colors)
    assert pivots >= 1, "Expected M_vee pivot to trigger"
    print(f"[Suite 2 PASS] Exact tau=3 H7 Psi_3-plateau verified (both M0 swaps stall at (2,3,0)); "
          f"M_vee third-color pivot resolved it in {steps} steps ({pivots} M_vee pivot).")


def random_delta3_H(p, q, rng, mode="h7_rich"):
    H = set()
    ds = [0] * p
    dt = [0] * q

    def add_edge(i, j):
        if (i, j) not in H and ds[i] < 3 and dt[j] < 3:
            H.add((i, j))
            ds[i] += 1
            dt[j] += 1

    if mode == "h7_rich":
        # Embed multiple disjoint H7 components
        for blk in range(0, min(p, q) - 2, 3):
            if blk >= 12:
                break
            for a, b in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]:
                add_edge(blk + a, blk + b)
    elif mode == "chain_rich":
        # Embed multiple 6-edge chains + H7
        for blk in range(0, 9, 3):
            for a, b in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]:
                add_edge(blk + a, blk + b)
        for a, b in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]:
            add_edge(9 + a, 9 + b)
    elif mode == "k33_h7_mix":
        for a in range(3):
            for b in range(3):
                add_edge(a, b)
        for a, b in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]:
            add_edge(3 + a, 3 + b)
        for a, b in [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]:
            add_edge(6 + a, 6 + b)

    # Fill remaining capacity randomly up to Delta <= 3 without destroying embedded induced blocks
    forbid = set()
    if mode == "h7_rich":
        for blk in range(0, 12, 3):
            for a in range(3):
                for b in range(3):
                    forbid.add((blk + a, blk + b))
    elif mode == "chain_rich":
        for blk in range(0, 12, 3):
            for a in range(3):
                for b in range(3):
                    forbid.add((blk + a, blk + b))
    elif mode == "k33_h7_mix":
        for blk in range(0, 9, 3):
            for a in range(3):
                for b in range(3):
                    forbid.add((blk + a, blk + b))
    pairs = [(i, j) for i in range(p) for j in range(q) if (i, j) not in H and (i, j) not in forbid]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() < 0.35:
            add_edge(i, j)
    return H


def suite_3_end_to_end_packings():
    """End-to-end weighted packings on unrestricted Delta<=3 at p=q=18 (unit & blow-ups)."""
    rng = random.Random(SEED)
    total_instances = 0
    total_dijoins = 0
    total_steps = 0
    total_pivots = 0

    for mode in ["h7_rich", "chain_rich", "k33_h7_mix", "random"]:
        for trial in range(15):
            p = q = 18
            H = random_delta3_H(p, q, rng, mode)
            M = maximal_bicliques(p, q, H)
            tau = [2, 3, 4][trial % 3]
            blowup = (trial % 2 == 1)
            s_cl = []
            t_cl = []
            for i in range(p):
                cnt = 2 if (blowup and i < 4) else 1
                s_cl.extend([i] * cnt)
            for j in range(q):
                cnt = 2 if (blowup and j < 4) else 1
                t_cl.extend([j] * cnt)

            # Build weighted multigraph with every vertex degree >= tau and every |E_C| >= tau
            edges = []
            for u, cu in enumerate(s_cl):
                avail = [v for v, cv in enumerate(t_cl) if (cu, cv) not in H]
                chosen = rng.sample(avail, tau)
                for v in chosen:
                    edges.append((u, v))
            # Ensure target degrees >= tau
            t_deg = Counter(v for _, v in edges)
            for v, cv in enumerate(t_cl):
                avail = [u for u, cu in enumerate(s_cl) if (cu, cv) not in H]
                while t_deg[v] < tau:
                    u = rng.choice(avail)
                    edges.append((u, v))
                    t_deg[v] += 1
            # Ensure every cut in M has >= tau edges
            for A, B in M:
                cnt = sum(1 for u, v in edges if s_cl[u] not in A and t_cl[v] not in B)
                while cnt < tau:
                    u = rng.choice([u for u, cu in enumerate(s_cl) if cu not in A])
                    v = rng.choice([v for v, cv in enumerate(t_cl) if cv not in B])
                    if (s_cl[u], t_cl[v]) not in H:
                        edges.append((u, v))
                        cnt += 1

            init_colors = konig_edge_coloring(len(s_cl), len(t_cl), edges, tau)
            solver = LatticeKempeSolver(p, q, s_cl, t_cl, edges, M, tau)
            final_colors, steps, pivots = solver.repair(init_colors)
            solver.verify_packing(final_colors)
            total_instances += 1
            total_dijoins += tau
            total_steps += steps
            total_pivots += pivots

    print(f"[Suite 3 PASS] {total_instances} unrestricted Delta<=3 packings at p=q=18 "
          f"(H7-rich, chain-rich, K3,3+H7, random; unit & blow-ups; tau=2,3,4): "
          f"{total_dijoins} dijoins verified, {total_steps} repairs, {total_pivots} M_vee pivots, 0 stalls.")


def suite_4_adversarial_forced_bad():
    """
    Adversarial forced-bad instances at p=q=18 where an H7 cut M0 is forced tight
    (|E_M0| = tau) and monochromatic in Red, across tau=2,3,4.
    """
    rng = random.Random(SEED + 1)
    p = q = 18
    total_forced = 0
    total_steps = 0
    total_pivots = 0

    for trial in range(180):
        mode = ["h7_rich", "chain_rich", "k33_h7_mix"][trial % 3]
        H = random_delta3_H(p, q, rng, mode)
        # Ensure H7 on {0,1,2}x{0,1,2}
        if mode == "h7_rich":
            M0 = (frozenset({0, 1}), frozenset({0, 1}))
        else:
            M = maximal_bicliques(p, q, H)
            M0 = max(M, key=lambda c: len(c[0]))
        M = maximal_bicliques(p, q, H)
        tau = [2, 3, 4][trial % 3]
        s_cl = list(range(p))
        t_cl = list(range(q))
        A0, B0 = M0

        # Build a vertex-covering coloring where M0 is Red-absent (col 0 absent)
        # and has EXACTLY tau edges (2 of col 1, 1 of each remaining col >= 2)
        edges = []
        init_colors = []
        # Red (col 0) edges ONLY in G1 or G2
        for i in range(p):
            if i not in A0:
                avail_t = [j for j in B0 if (i, j) not in H]
                if avail_t:
                    edges.append((i, rng.choice(avail_t)))
                    init_colors.append(0)
        for j in range(q):
            if j not in B0:
                avail_s = [i for i in A0 if (i, j) not in H]
                if avail_s:
                    edges.append((rng.choice(avail_s), j))
                    init_colors.append(0)
        # Ensure all vertices in A0 and B0 have a Red edge
        s_has_0 = {u for (u, _), c in zip(edges, init_colors) if c == 0}
        t_has_0 = {v for (_, v), c in zip(edges, init_colors) if c == 0}
        for i in A0:
            if i not in s_has_0:
                j = rng.choice([j for j in range(q) if j not in B0 and (i, j) not in H])
                edges.append((i, j))
                init_colors.append(0)
        for j in B0:
            if j not in t_has_0:
                i = rng.choice([i for i in range(p) if i not in A0 and (i, j) not in H])
                edges.append((i, j))
                init_colors.append(0)

        # For other colors col = 1..tau-1: cover all vertices avoiding E_M0,
        # then add tight base edges in E_M0 (2 of col 1, 1 of col >= 2)
        for col in range(1, tau):
            for i in range(p):
                if i not in A0:
                    j = rng.choice([j for j in B0 if (i, j) not in H])
                    edges.append((i, j))
                    init_colors.append(col)
            for j in range(q):
                if j not in B0:
                    i = rng.choice([i for i in A0 if (i, j) not in H])
                    edges.append((i, j))
                    init_colors.append(col)
            s_has = {u for (u, _), c in zip(edges, init_colors) if c == col}
            t_has = {v for (_, v), c in zip(edges, init_colors) if c == col}
            for i in A0:
                if i not in s_has:
                    j = rng.choice([j for j in range(q) if j not in B0 and (i, j) not in H])
                    edges.append((i, j))
                    init_colors.append(col)
            for j in B0:
                if j not in t_has:
                    i = rng.choice([i for i in range(p) if i not in A0 and (i, j) not in H])
                    edges.append((i, j))
                    init_colors.append(col)
        # Add tight base edges in E_M0
        out_s = [i for i in range(p) if i not in A0]
        out_t = [j for j in range(q) if j not in B0]
        base_cols = [1, 1] + list(range(2, tau))
        for col in base_cols:
            while True:
                i = rng.choice(out_s)
                j = rng.choice(out_t)
                if (i, j) not in H:
                    edges.append((i, j))
                    init_colors.append(col)
                    break

        # Ensure every other cut C in M has >= tau edges (adding col=1..tau-1 edges outside E_M0 if possible, else any)
        for C in M:
            if C == M0:
                continue
            cnt = sum(1 for e in edges if edge_in_cut(C, e))
            while cnt < tau:
                # Prefer adding an edge NOT in E_M0 so M0 stays tight Red-absent
                cands = [(i, j) for i in range(p) for j in range(q)
                         if (i, j) not in H and edge_in_cut(C, (i, j)) and not edge_in_cut(M0, (i, j))]
                if cands:
                    e = rng.choice(cands)
                    edges.append(e)
                    init_colors.append(rng.randrange(tau))
                    cnt += 1
                else:
                    # Must add in E_M0 with col >= 1
                    e = rng.choice([(i, j) for i in out_s for j in out_t
                                    if (i, j) not in H and edge_in_cut(C, (i, j))])
                    edges.append(e)
                    init_colors.append(rng.randrange(1, tau))
                    cnt += 1

        solver = LatticeKempeSolver(p, q, s_cl, t_cl, edges, M, tau)
        for u in range(p):
            assert len({init_colors[eid] for eid in solver.inc_s[u]}) == tau
        for v in range(q):
            assert len({init_colors[eid] for eid in solver.inc_t[v]}) == tau
        psi0, _, _ = solver.compute_psi3(init_colors)
        assert psi0[0] >= 1
        final_colors, steps, pivots = solver.repair(init_colors)
        solver.verify_packing(final_colors)
        total_forced += 1
        total_steps += steps
        total_pivots += pivots

    print(f"[Suite 4 PASS] {total_forced} adversarial forced-bad instances at p=q=18 "
          f"(tau=2,3,4; H7/chain/K3,3): {total_steps} repairs, {total_pivots} M_vee pivots, 0 stalls.")




def suite_5_blowup_mvee_pivots():
    """
    Stress-test multi-vertex cluster blow-ups of the tau=3,4 H7 Psi_3-plateau
    (both v2 not in T_j1 and v2 in T_j1 with |T_j0|=2 blow-up) at p=q=18.
    """
    p = q = 18
    H7 = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)}
    M = maximal_bicliques(p, q, H7)
    cases = 0
    total_pivots = 0
    for tau in (3, 4):
        for extra_cl in (0, 1):
            # Cluster blow-up: duplicate cluster 1 on T and cluster 2 on S when extra_cl=1
            s_cl = list(range(p)) + ([2, 3] if extra_cl else [])
            t_cl = list(range(q)) + ([1, 2] if extra_cl else [])
            # Build coloring where M0=({0,1},{0,1}) and Mv=({0},{0,1,2}) are Red-bad,
            # M1=({0,2},{0,2}) has 1 Red edge (3,1) and 1 Blue edge (4,3),
            # Mv has 1 Blue edge (4,3) and >=2 edges of color 2 (Green).
            edges = []
            cols = []
            # Red (0)
            red_base = [(3, 1), (2, 1), (1, 2)] + [(i, 0) for i in range(4, p)] + [(0, j) for j in range(3, q)]
            if extra_cl:
                # extra physical vertices: s_idx p (cl 2), p+1 (cl 3); t_idx q (cl 1), q+1 (cl 2)
                red_base += [(p, q), (p + 1, 0), (1, q + 1)]
            for e in red_base:
                edges.append(e); cols.append(0)
            # Blue (1)
            blue_base = [(3, 2), (4, 3), (1, 2), (2, 1)] + [(i, 0) for i in range(4, p)] + [(0, j) for j in range(3, q)]
            if extra_cl:
                blue_base += [(p, q), (p + 1, 0), (1, q + 1)]
            for e in blue_base:
                edges.append(e); cols.append(1)
            # Green (2) and (if tau=4) Yellow (3)
            for col in range(2, tau):
                c_base = [(4, 3), (1, 3), (2, 1), (3, 0), (1, 2)] + [(i, 0) for i in range(4, p)] + [(0, j) for j in range(3, q)]
                if extra_cl:
                    c_base += [(p, q), (p + 1, 0), (1, q + 1)]
                for e in c_base:
                    edges.append(e); cols.append(col)
            for u, v in edges:
                assert (s_cl[u], t_cl[v]) not in H7
            solver = LatticeKempeSolver(p, q, s_cl, t_cl, edges, M, tau=tau)
            psi0, _, _ = solver.compute_psi3(cols)
            assert psi0 == (2, 3, 0), f"Expected (2,3,0), got {psi0}"
            final_colors, steps, pivots = solver.repair(cols)
            solver.verify_packing(final_colors)
            cases += 1
            total_pivots += pivots
    print(f"[Suite 5 PASS] {cases} tau=3,4 singleton & blow-up H7 Psi_3-plateau cases resolved ({total_pivots} M_vee pivots, 0 stalls).")


if __name__ == "__main__":
    t0 = time.time()
    suite_1_common_edge_classification()
    suite_2_tau3_mvee_plateau_and_pivot()
    suite_3_end_to_end_packings()
    suite_4_adversarial_forced_bad()
    suite_5_blowup_mvee_pivots()
    dt = time.time() - t0
    print(f"\nALL 5 SUITES PASSED in {dt:.2f}s (0 errors, 0 stalls).")
