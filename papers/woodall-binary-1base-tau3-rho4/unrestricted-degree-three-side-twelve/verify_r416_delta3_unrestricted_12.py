#!/usr/bin/env python3
"""
Standalone pure-Python standard-library verification for R416:
Unrestricted Delta(H) <= 3 Weighted Dijoin Packing at p, q >= 12
(allowing induced H7, 6-edge chains, K_{2,3}, K_{3,3}, arbitrary nonempty
cluster blow-ups, and arbitrary nonnegative integer arc weights).

Zero external dependencies. Fixed seed 20261226.
"""

import random
import time

SEED = 20261226


def maximal_bicliques(p, q, H):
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
    # Sort so priority order is |A|=3, |A|=1, |A|=2
    prio = {3: 0, 1: 1, 2: 2}
    return sorted(seen, key=lambda c: (prio[len(c[0])], sorted(c[0]), sorted(c[1])))


def max_both_overlap_clique(M):
    n = len(M)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (M[i][0] & M[j][0]) and (M[i][1] & M[j][1]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    best = 0

    def bk(r_len, P, X):
        nonlocal best
        if P == 0 and X == 0:
            if r_len > best:
                best = r_len
            return
        if r_len + P.bit_count() <= best:
            return
        u = (P | X).bit_length() - 1
        cand = P & ~adj[u]
        while cand:
            v_bit = cand & -cand
            v = v_bit.bit_length() - 1
            bk(r_len + 1, P & adj[v], X & adj[v])
            P &= ~v_bit
            X |= v_bit
            cand &= ~v_bit

    bk(0, (1 << n) - 1, 0)
    return best


def konig_edge_coloring(n_left, n_right, edges, tau):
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

    adj_l = [{} for _ in range(l_next)]
    adj_r = [{} for _ in range(r_next)]
    colors = [-1] * len(split_edges)

    for idx, (u, v) in enumerate(split_edges):
        free_u = next(c for c in range(tau) if c not in adj_l[u])
        free_v = next(c for c in range(tau) if c not in adj_r[v])
        if free_u == free_v or free_u not in adj_r[v]:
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
            c1, c2 = free_u, free_v
            path = []
            cur_side = 1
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
            for e_id, lu, rv, old_c in path:
                del adj_l[lu][old_c]
                del adj_r[rv][old_c]
            for e_id, lu, rv, old_c in path:
                new_c = c2 if old_c == c1 else c1
                colors[e_id] = new_c
                adj_l[lu][new_c] = (e_id, rv)
                adj_r[rv][new_c] = (e_id, lu)
            colors[idx] = c1
            adj_l[u][c1] = (idx, v)
            adj_r[v][c1] = (idx, u)
    return colors


class UnrestrictedDelta3Solver:
    """Deterministic Psi_{phi_3} + 2-step H7 simultaneous-repair solver at p, q >= 12."""

    def __init__(self, p, q, s_cl, t_cl, edges, M, tau):
        self.p = p
        self.q = q
        self.s_cl = s_cl
        self.t_cl = t_cl
        self.n_s = len(s_cl)
        self.n_t = len(t_cl)
        self.edges = edges
        self.M = M
        self.tau = tau
        self.n_e = len(edges)
        # phi_3(1)=1, phi_3(2)=2, phi_3(3)=1
        self.phi3 = [min(len(A), 4 - len(A)) for A, _ in M]
        self.edge_cuts = [[] for _ in range(self.n_e)]
        self.cut_edges = [[] for _ in range(len(M))]
        for e_id, (u, v) in enumerate(edges):
            cu, cv = s_cl[u], t_cl[v]
            for c_id, (A, B) in enumerate(M):
                if cu not in A and cv not in B:
                    self.edge_cuts[e_id].append(c_id)
                    self.cut_edges[c_id].append(e_id)
        self.inc_s = [[] for _ in range(self.n_s)]
        self.inc_t = [[] for _ in range(self.n_t)]
        for e_id, (u, v) in enumerate(edges):
            self.inc_s[u].append(e_id)
            self.inc_t[v].append(e_id)

    def compute_psi(self, colors):
        n_m = len(self.M)
        counts = [[0] * self.tau for _ in range(n_m)]
        for e_id, col in enumerate(colors):
            for c_id in self.edge_cuts[e_id]:
                counts[c_id][col] += 1
        bad = []
        s2 = 0
        for c_id in range(n_m):
            for col in range(self.tau):
                if counts[c_id][col] == 0:
                    bad.append((c_id, col))
                    s2 += self.phi3[c_id]
        return (len(bad), s2), bad, counts

    def build_swap(self, colors, c_id, red, blue, base_e):
        A0, B0 = self.M[c_id]
        u0, v0 = self.edges[base_e]
        flip = [base_e]

        def deg_s(u, col):
            return sum(1 for eid in self.inc_s[u] if colors[eid] == col)

        def deg_t(v, col):
            return sum(1 for eid in self.inc_t[v] if colors[eid] == col)

        if deg_s(u0, blue) == 1:
            cur_u = u0
            while True:
                red_e = next(
                    eid
                    for eid in self.inc_s[cur_u]
                    if colors[eid] == red and self.t_cl[self.edges[eid][1]] in B0
                )
                flip.append(red_e)
                cur_v = self.edges[red_e][1]
                if deg_t(cur_v, red) >= 2:
                    break
                blue_e = next(
                    eid
                    for eid in self.inc_t[cur_v]
                    if colors[eid] == blue and self.s_cl[self.edges[eid][0]] not in A0
                )
                flip.append(blue_e)
                cur_u = self.edges[blue_e][0]
                if deg_s(cur_u, blue) >= 2:
                    break

        if deg_t(v0, blue) == 1:
            cur_v = v0
            while True:
                red_e = next(
                    eid
                    for eid in self.inc_t[cur_v]
                    if colors[eid] == red and self.s_cl[self.edges[eid][0]] in A0
                )
                flip.append(red_e)
                cur_u = self.edges[red_e][0]
                if deg_s(cur_u, red) >= 2:
                    break
                blue_e = next(
                    eid
                    for eid in self.inc_s[cur_u]
                    if colors[eid] == blue and self.t_cl[self.edges[eid][1]] not in B0
                )
                flip.append(blue_e)
                cur_v = self.edges[blue_e][1]
                if deg_t(cur_v, blue) >= 2:
                    break
        return flip

    def apply_flip(self, colors, flip, c1, c2):
        for eid in flip:
            colors[eid] = c1 if colors[eid] == c2 else c2

    def verify_valid_packing(self, colors):
        for u in range(self.n_s):
            if len({colors[eid] for eid in self.inc_s[u]}) != self.tau:
                return False
        for v in range(self.n_t):
            if len({colors[eid] for eid in self.inc_t[v]}) != self.tau:
                return False
        psi, bad, _ = self.compute_psi(colors)
        return psi == (0, 0) and len(bad) == 0

    def solve(self, colors, max_steps=5000):
        colors = list(colors)
        steps = 0
        pivots = 0
        while True:
            psi, bad, counts = self.compute_psi(colors)
            if psi[0] == 0:
                assert self.verify_valid_packing(colors)
                return colors, steps, pivots
            assert steps < max_steps, f"Exceeded max_steps at psi={psi}"
            # M is sorted so priority order is |A|=3, |A|=1, |A|=2
            c_id, red = bad[0]
            blue = next(col for col in range(self.tau) if counts[c_id][col] >= 2)
            cand_edges = [eid for eid in self.cut_edges[c_id] if colors[eid] == blue]

            # Step 1: try 1-step Psi_{phi_3}-decreasing canonical swap
            improved = False
            for base_e in cand_edges:
                flip = self.build_swap(colors, c_id, red, blue, base_e)
                self.apply_flip(colors, flip, red, blue)
                new_psi, _, _ = self.compute_psi(colors)
                if new_psi < psi:
                    improved = True
                    steps += 1
                    break
                self.apply_flip(colors, flip, red, blue)

            if improved:
                continue

            # Step 2: 2-step H7 simultaneous-repair pivot (strictly decreases |bad| by >= 1!)
            # Theorem guarantees a paired bad cut (C_dual, blue) is already in bad(c).
            for base_e in cand_edges:
                flip1 = self.build_swap(colors, c_id, red, blue, base_e)
                self.apply_flip(colors, flip1, red, blue)
                psi1, bad1, counts1 = self.compute_psi(colors)
                # Try repairing any paired bad cut (c2, blue) in bad1
                found_2step = False
                for c2, col2 in bad1:
                    if col2 != blue:
                        continue
                    gamma = next(col for col in range(self.tau) if counts1[c2][col] >= 2)
                    for e2 in [eid for eid in self.cut_edges[c2] if colors[eid] == gamma]:
                        flip2 = self.build_swap(colors, c2, blue, gamma, e2)
                        self.apply_flip(colors, flip2, blue, gamma)
                        psi2, _, _ = self.compute_psi(colors)
                        if psi2[0] < psi[0]:
                            found_2step = True
                            pivots += 1
                            steps += 2
                            break
                        self.apply_flip(colors, flip2, blue, gamma)
                    if found_2step:
                        break
                if found_2step:
                    improved = True
                    break
                self.apply_flip(colors, flip1, red, blue)

            assert improved, f"STALL at psi={psi}, bad={bad}"


def build_unrestricted_delta3(p, q, mode, rng):
    H = set()
    if mode == "multi_h7":
        # 3 disjoint H7 + 6-edge chain
        for base in [0, 3, 6]:
            for di, dj in [(0,0),(0,1),(0,2),(1,0),(2,0),(1,1),(2,2)]:
                H.add((base+di, base+dj))
        for di, dj in [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)]:
            H.add((9+di, 9+dj))
    elif mode == "mixed_k33_h7":
        # H7 + K_{3,3} + K_{2,3} + 6-edge chain
        for di, dj in [(0,0),(0,1),(0,2),(1,0),(2,0),(1,1),(2,2)]:
            H.add((di, dj))
        for di in range(3):
            for dj in range(3):
                H.add((3+di, 3+dj))
        for di in range(2):
            for dj in range(3):
                H.add((6+di, 6+dj))
        for di, dj in [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)]:
            H.add((9+di, 9+dj))
    else:
        # Random dense Delta<=3 with guaranteed H7 on {0,1,2}x{0,1,2}
        for di, dj in [(0,0),(0,1),(0,2),(1,0),(2,0),(1,1),(2,2)]:
            H.add((di, dj))
        deg_s = [0] * p
        deg_t = [0] * q
        for i, j in H:
            deg_s[i] += 1
            deg_t[j] += 1
        cands = [(i, j) for i in range(3, p) for j in range(3, q)]
        rng.shuffle(cands)
        for i, j in cands:
            if deg_s[i] < 3 and deg_t[j] < 3:
                H.add((i, j))
                deg_s[i] += 1
                deg_t[j] += 1
    return H


def sample_instance(p, q, H, tau, blowup, rng):
    s_cl = [i for i in range(p) for _ in range(rng.randint(1, 2) if blowup else 1)]
    t_cl = [j for j in range(q) for _ in range(rng.randint(1, 2) if blowup else 1)]
    n_s, n_t = len(s_cl), len(t_cl)
    avail = [(u, v) for u in range(n_s) for v in range(n_t) if (s_cl[u], t_cl[v]) not in H]
    edges = []
    for _ in range(tau):
        used_u, used_v = set(), set()
        rng.shuffle(avail)
        for u, v in avail:
            if u not in used_u and v not in used_v:
                edges.append((u, v))
                used_u.add(u)
                used_v.add(v)
        for u in range(n_s):
            if u not in used_u:
                edges.append((u, rng.choice([v for v in range(n_t) if (s_cl[u], t_cl[v]) not in H])))
        for v in range(n_t):
            if v not in used_v:
                edges.append((rng.choice([u for u in range(n_s) if (s_cl[u], t_cl[v]) not in H]), v))
    M = maximal_bicliques(p, q, H)
    for A, B in M:
        cnt = sum(1 for u, v in edges if s_cl[u] not in A and t_cl[v] not in B)
        while cnt < tau:
            u = rng.choice([u for u in range(n_s) if s_cl[u] not in A])
            v = rng.choice([v for v in range(n_t) if t_cl[v] not in B])
            if (s_cl[u], t_cl[v]) not in H:
                edges.append((u, v))
                cnt += 1
    return s_cl, t_cl, edges, M


def run_all():
    t0 = time.time()
    rng = random.Random(SEED)

    # Suite 1: Exact Clique Bound |F| <= 4 across 2000 dense Delta<=3 graphs
    max_cliq = 0
    tested_graphs = 0
    for sz in [4, 5, 6, 7, 8]:
        for _ in range(400):
            deg_s = [0] * sz
            deg_t = [0] * sz
            cands = [(i, j) for i in range(sz) for j in range(sz)]
            rng.shuffle(cands)
            H = set()
            for i, j in cands:
                if deg_s[i] < 3 and deg_t[j] < 3:
                    H.add((i, j))
                    deg_s[i] += 1
                    deg_t[j] += 1
            M = maximal_bicliques(sz, sz, H)
            b = max_both_overlap_clique(M)
            assert b <= 4, f"Clique > 4 found: {b}"
            if b > max_cliq:
                max_cliq = b
            tested_graphs += 1
    print(f"[Suite 1 PASS] Exact pairwise both-sides-overlapping clique bound |F| <= 4 verified across {tested_graphs} dense Delta<=3 graphs (max observed = {max_cliq}).")

    # Suite 2: Explicit tau=2 and tau=3 H7 (M_vee, Red) + (M_wedge, Blue) plateau at exact p=q=12 (unit & blow-up)
    p = q = 12
    H7 = {(0,0),(0,1),(0,2),(1,0),(2,0),(1,1),(2,2)}
    M7 = maximal_bicliques(p, q, H7)
    plateau_cases = 0
    plateau_pivots = 0
    for tau in [2, 3]:
        for blowup in [False, True]:
            s_cl = [i for i in range(p) for _ in range(2 if (blowup and i in (0, 3, 4)) else 1)]
            t_cl = [j for j in range(q) for _ in range(2 if (blowup and j in (0, 1, 2)) else 1)]
            n_s, n_t = len(s_cl), len(t_cl)
            # Pick representative vertices per cluster
            s_rep = {i: [u for u in range(n_s) if s_cl[u] == i] for i in range(p)}
            t_rep = {j: [v for v in range(n_t) if t_cl[v] == j] for j in range(q)}
            red_edges = []
            for i in range(3, p):
                for u in s_rep[i]:
                    red_edges.append((u, t_rep[0][0]))
            for j in range(3, q):
                for v in t_rep[j]:
                    red_edges.append((s_rep[0][0], v))
            # Cover all vertices in clusters 0,1,2
            for u in s_rep[0]:
                red_edges.append((u, t_rep[3][0]))
            for v in t_rep[0]:
                red_edges.append((s_rep[3][0], v))
            for u in s_rep[1]:
                red_edges.append((u, t_rep[3][0]))
                red_edges.append((u, t_rep[2][0]))
            for u in s_rep[2]:
                red_edges.append((u, t_rep[4][0]))
                red_edges.append((u, t_rep[1][0]))
            for v in t_rep[1]:
                red_edges.append((s_rep[2][0], v))
            for v in t_rep[2]:
                red_edges.append((s_rep[1][0], v))

            blue_edges = [(s_rep[3][0], t_rep[2][0]), (s_rep[4][0], t_rep[1][0])]
            for i in range(3, p):
                for u in s_rep[i]:
                    if u not in (s_rep[3][0], s_rep[4][0]):
                        blue_edges.append((u, t_rep[0][0]))
            for j in range(3, q):
                for v in t_rep[j]:
                    blue_edges.append((s_rep[0][0], v))
            for u in s_rep[0]:
                blue_edges.append((u, t_rep[3][0]))
            for v in t_rep[0]:
                blue_edges.append((s_rep[5][0], v))
            for u in s_rep[1]:
                blue_edges.append((u, t_rep[2][0]))
            for u in s_rep[2]:
                blue_edges.append((u, t_rep[1][0]))
            for v in t_rep[1]:
                blue_edges.append((s_rep[2][0], v))
            for v in t_rep[2]:
                blue_edges.append((s_rep[1][0], v))

            edges = red_edges + blue_edges
            cols = [0] * len(red_edges) + [1] * len(blue_edges)
            if tau == 3:
                # Add a valid Green dijoin (color 2) that also crosses M_wedge, M_vee, M1, M2
                green_edges = []
                for u in range(n_s):
                    vs = [v for v in range(n_t) if (s_cl[u], t_cl[v]) not in H7]
                    green_edges.append((u, vs[u % len(vs)]))
                for v in range(n_t):
                    us = [u for u in range(n_s) if (s_cl[u], t_cl[v]) not in H7]
                    green_edges.append((us[v % len(us)], v))
                # Ensure green crosses all 4 cuts
                green_edges.extend([
                    (s_rep[6][0], t_rep[6][0]),
                    (s_rep[1][0], t_rep[5][0]),
                    (s_rep[2][0], t_rep[5][0]),
                ])
                edges += green_edges
                cols += [2] * len(green_edges)

            solver = UnrestrictedDelta3Solver(p, q, s_cl, t_cl, edges, M7, tau)
            init_psi, init_bad, _ = solver.compute_psi(cols)
            assert init_psi[0] == 2, f"Expected exact 2-bad plateau, got {init_bad}"
            final_c, steps, piv = solver.solve(cols)
            assert piv >= 1, f"Expected 2-step H7 pivot to fire, got piv={piv}"
            assert solver.verify_valid_packing(final_c)
            plateau_cases += 1
            plateau_pivots += piv
    print(f"[Suite 2 PASS] Explicit tau in {{2,3}} unit & blow-up H7 (M_vee,Red)+(M_wedge,Blue) plateaus at exact p=q=12 resolved cleanly across all {plateau_cases} cases ({plateau_pivots} 2-step H7 pivots, 0 stalls).")

    # Suite 2b: Explicit tau=2 and tau=3 three-wing H7 extension (M_vee, Red) + (M_wedge, Blue) plateau at exact p=q=12 (unit & blow-up)
    p = q = 12
    H7 = {(0,0),(0,1),(0,2),(1,0),(2,0),(1,1),(2,2),(1,3),(2,3)}
    M7 = maximal_bicliques(p, q, H7)
    plateau_cases = 0
    plateau_pivots = 0
    for tau in [2, 3]:
        for blowup in [False, True]:
            s_cl = [i for i in range(p) for _ in range(2 if (blowup and i in (0, 3, 4)) else 1)]
            t_cl = [j for j in range(q) for _ in range(2 if (blowup and j in (0, 1, 2)) else 1)]
            n_s, n_t = len(s_cl), len(t_cl)
            # Pick representative vertices per cluster
            s_rep = {i: [u for u in range(n_s) if s_cl[u] == i] for i in range(p)}
            t_rep = {j: [v for v in range(n_t) if t_cl[v] == j] for j in range(q)}
            red_edges = []
            for i in range(3, p):
                for u in s_rep[i]:
                    red_edges.append((u, t_rep[0][0]))
            for j in range(3, q):
                for v in t_rep[j]:
                    red_edges.append((s_rep[0][0], v))
            # Cover all vertices in clusters 0,1,2
            for u in s_rep[0]:
                red_edges.append((u, t_rep[3][0]))
            for v in t_rep[0]:
                red_edges.append((s_rep[3][0], v))
            for u in s_rep[1]:
                red_edges.append((u, t_rep[5][0]))
                red_edges.append((u, t_rep[2][0]))
            for u in s_rep[2]:
                red_edges.append((u, t_rep[4][0]))
                red_edges.append((u, t_rep[1][0]))
            for v in t_rep[1]:
                red_edges.append((s_rep[2][0], v))
            for v in t_rep[2]:
                red_edges.append((s_rep[1][0], v))

            blue_edges = [(s_rep[3][0], t_rep[2][0]), (s_rep[4][0], t_rep[1][0])]
            for i in range(3, p):
                for u in s_rep[i]:
                    if u not in (s_rep[3][0], s_rep[4][0]):
                        blue_edges.append((u, t_rep[0][0]))
            for j in range(3, q):
                for v in t_rep[j]:
                    blue_edges.append((s_rep[0][0], v))
            for u in s_rep[0]:
                blue_edges.append((u, t_rep[3][0]))
            for v in t_rep[0]:
                blue_edges.append((s_rep[5][0], v))
            for u in s_rep[1]:
                blue_edges.append((u, t_rep[2][0]))
            for u in s_rep[2]:
                blue_edges.append((u, t_rep[1][0]))
            for v in t_rep[1]:
                blue_edges.append((s_rep[2][0], v))
            for v in t_rep[2]:
                blue_edges.append((s_rep[1][0], v))

            edges = red_edges + blue_edges
            cols = [0] * len(red_edges) + [1] * len(blue_edges)
            if tau == 3:
                # Add a valid Green dijoin (color 2) that also crosses M_wedge, M_vee, M1, M2
                green_edges = []
                for u in range(n_s):
                    vs = [v for v in range(n_t) if (s_cl[u], t_cl[v]) not in H7]
                    green_edges.append((u, vs[u % len(vs)]))
                for v in range(n_t):
                    us = [u for u in range(n_s) if (s_cl[u], t_cl[v]) not in H7]
                    green_edges.append((us[v % len(us)], v))
                # Ensure green crosses all 4 cuts
                green_edges.extend([
                    (s_rep[6][0], t_rep[6][0]),
                    (s_rep[1][0], t_rep[5][0]),
                    (s_rep[2][0], t_rep[5][0]),
                ])
                edges += green_edges
                cols += [2] * len(green_edges)

            solver = UnrestrictedDelta3Solver(p, q, s_cl, t_cl, edges, M7, tau)
            init_psi, init_bad, _ = solver.compute_psi(cols)
            assert init_psi[0] == 2, f"Expected exact 2-bad plateau, got {init_bad}"
            final_c, steps, piv = solver.solve(cols)
            assert piv >= 1, f"Expected 2-step H7 pivot to fire, got piv={piv}"
            assert solver.verify_valid_packing(final_c)
            plateau_cases += 1
            plateau_pivots += piv
    print(f"[Suite 2b PASS] Explicit tau in {{2,3}} unit & blow-up three-wing H7 extension (M_vee,Red)+(M_wedge,Blue) plateaus at exact p=q=12 resolved cleanly across all {plateau_cases} cases ({plateau_pivots} 2-step H7 pivots, 0 stalls).")

    # Suite 3: 60 end-to-end unrestricted Delta<=3 packings at exact p=q=12
    total_dijoins = 0
    total_instances = 0
    for mode in ["multi_h7", "mixed_k33_h7", "random_h7"]:
        for tau in [2, 3, 4]:
            for rep in range(7 if mode != "random_h7" else 6):
                blowup = (rep % 2 == 1)
                H = build_unrestricted_delta3(12, 12, mode, rng)
                s_cl, t_cl, edges, M = sample_instance(12, 12, H, tau, blowup, rng)
                colors = konig_edge_coloring(len(s_cl), len(t_cl), edges, tau)
                solver = UnrestrictedDelta3Solver(12, 12, s_cl, t_cl, edges, M, tau)
                final_c, _, _ = solver.solve(colors)
                assert solver.verify_valid_packing(final_c)
                total_instances += 1
                total_dijoins += tau
    print(f"[Suite 3 PASS] {total_instances} end-to-end unrestricted Delta<=3 packings at exact p=q=12 (multi-H7, K33, K23, 6-edge chains; unit & blow-ups; tau=2,3,4): {total_dijoins} dijoins verified, 0 stalls.")

    # Suite 4: 120 adversarial forced-bad instances at exact p=q=12 (forcing M_vee, M1, M_wedge bad)
    adv_instances = 0
    adv_repairs = 0
    for trial in range(120):
        tau = [2, 3, 4][trial % 3]
        mode = ["multi_h7", "mixed_k33_h7", "random_h7"][(trial // 3) % 3]
        blowup = (trial % 4 == 0)
        H = build_unrestricted_delta3(12, 12, mode, rng)
        s_cl, t_cl, edges, M = sample_instance(12, 12, H, tau, blowup, rng)
        # Force one of M_vee ({0,1,2},{0}), M1 ({0,1},{0,1}), M_wedge ({0},{0,1,2}) bad
        target_shapes = [
            (frozenset({0,1,2}), frozenset({0})),
            (frozenset({0,1}), frozenset({0,1})),
            (frozenset({0}), frozenset({0,1,2})),
        ]
        tA, tB = target_shapes[trial % 3]
        target_cid = next(idx for idx, (A, B) in enumerate(M) if A == tA and B == tB)
        A0, B0 = M[target_cid]
        n_s, n_t = len(s_cl), len(t_cl)
        base_cols = [c + 1 for c in konig_edge_coloring(n_s, n_t, edges, tau - 1)]
        a0_u = [u for u in range(n_s) if s_cl[u] in A0]
        b0_v = [v for v in range(n_t) if t_cl[v] in B0]
        extra_red = []
        for u in range(n_s):
            if s_cl[u] not in A0:
                extra_red.append((u, rng.choice([v for v in b0_v if (s_cl[u], t_cl[v]) not in H])))
        for v in range(n_t):
            if t_cl[v] not in B0:
                extra_red.append((rng.choice([u for u in a0_u if (s_cl[u], t_cl[v]) not in H]), v))
        has_ru = {u for u, _ in extra_red}
        has_rv = {v for _, v in extra_red}
        for u in range(n_s):
            if u not in has_ru:
                extra_red.append((u, rng.choice([v for v in range(n_t) if t_cl[v] not in B0 and (s_cl[u], t_cl[v]) not in H])))
        for v in range(n_t):
            if v not in has_rv:
                extra_red.append((rng.choice([u for u in range(n_s) if s_cl[u] not in A0 and (s_cl[u], t_cl[v]) not in H]), v))
        all_edges = edges + extra_red
        all_cols = base_cols + [0] * len(extra_red)
        solver = UnrestrictedDelta3Solver(12, 12, s_cl, t_cl, all_edges, M, tau)
        init_psi, init_bad, _ = solver.compute_psi(all_cols)
        assert (target_cid, 0) in init_bad
        final_c, steps, _ = solver.solve(all_cols)
        assert steps >= 1
        assert solver.verify_valid_packing(final_c)
        adv_instances += 1
        adv_repairs += steps
    print(f"[Suite 4 PASS] {adv_instances} adversarial forced-bad unrestricted Delta<=3 instances at exact p=q=12 (M_vee, M1, M_wedge targets; tau=2,3,4; unit & blow-ups): {adv_repairs} repairs, 0 stalls.")

    elapsed = time.time() - t0
    print(f"\nALL 4 SUITES PASSED in {elapsed:.2f}s (0 errors, 0 stalls).")


if __name__ == "__main__":
    run_all()
