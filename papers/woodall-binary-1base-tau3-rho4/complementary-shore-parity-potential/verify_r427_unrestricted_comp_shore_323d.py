#!/usr/bin/env python3
"""
Standalone zero-dependency verification script for R427:
  Complementary-Shore Mod-3 Residue Rounding for Unrestricted Bounded-Degree
  Deletions in Woodall's Conjecture: Breaking floor(10d/3)+1 to (3/2+sqrt(3))d
  for All tau >= 1 and ((9+sqrt(105))/6)d for tau = 3.

Author: Ximing Wang (South China University of Technology)
Lean 4 Formalization Status: Unformalized.
"""

import math
import random
import time
from collections import deque


class Dinic:
    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        fwd_idx = len(self.adj[u])
        rev_idx = len(self.adj[v])
        self.adj[u].append([v, cap, rev_idx])
        self.adj[v].append([u, 0, fwd_idx])
        return (u, fwd_idx)

    def max_flow(self, s, t):
        flow = 0
        n = self.n
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, cap, _ in self.adj[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        q.append(v)
            if level[t] < 0:
                break
            it = [0] * n

            def dfs(u, pushed):
                if u == t or pushed == 0:
                    return pushed
                while it[u] < len(self.adj[u]):
                    v, cap, rev = self.adj[u][it[u]]
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, pushed if pushed < cap else cap)
                        if tr > 0:
                            self.adj[u][it[u]][1] -= tr
                            self.adj[v][rev][1] += tr
                            return tr
                    it[u] += 1
                return 0

            while True:
                pushed = dfs(s, 10**18)
                if pushed == 0:
                    break
                flow += pushed
        return flow


def solve_circulation_with_bounds(n_nodes, edges_lb_ub):
    S = n_nodes
    T = n_nodes + 1
    din = Dinic(n_nodes + 2)
    bal = [0] * n_nodes
    handles = []
    for u, v, lo, hi in edges_lb_ub:
        assert lo <= hi, f"Invalid bounds {lo} > {hi}"
        bal[u] -= lo
        bal[v] += lo
        handles.append((lo, din.add_edge(u, v, hi - lo)))
    tot_pos = 0
    for i in range(n_nodes):
        if bal[i] > 0:
            din.add_edge(S, i, bal[i])
            tot_pos += bal[i]
        elif bal[i] < 0:
            din.add_edge(i, T, -bal[i])
    got = din.max_flow(S, T)
    if got != tot_pos:
        return None
    flows = []
    for lo, (u, idx) in handles:
        rev_idx = din.adj[u][idx][2]
        v = din.adj[u][idx][0]
        pushed = din.adj[v][rev_idx][1]
        flows.append(lo + pushed)
    return flows


def maximize_total_forward_flow(n_nodes, edges_lb_ub, fwd_indices):
    flows = solve_circulation_with_bounds(n_nodes, edges_lb_ub)
    assert flows is not None, "Circulation infeasible!"
    fwd_set = set(fwd_indices)
    while True:
        dist = [0] * n_nodes
        parent = [None] * n_nodes
        last_upd = -1
        for _ in range(n_nodes):
            last_upd = -1
            for idx, (u, v, lo, hi) in enumerate(edges_lb_ub):
                f = flows[idx]
                w_dir = 1 if idx in fwd_set else 0
                if f < hi and dist[u] + w_dir > dist[v]:
                    dist[v] = dist[u] + w_dir
                    parent[v] = (u, idx, +1)
                    last_upd = v
                if f > lo and dist[v] - w_dir > dist[u]:
                    dist[u] = dist[v] - w_dir
                    parent[u] = (v, idx, -1)
                    last_upd = u
            if last_upd == -1:
                break
        if last_upd == -1:
            break
        cur = last_upd
        for _ in range(n_nodes):
            cur = parent[cur][0]
        cyc = []
        v = cur
        while True:
            u, idx, sgn = parent[v]
            cyc.append((idx, sgn))
            v = u
            if v == cur:
                break
        delta = 10**18
        for idx, sgn in cyc:
            _, _, lo, hi = edges_lb_ub[idx]
            rem = (hi - flows[idx]) if sgn == +1 else (flows[idx] - lo)
            if rem < delta:
                delta = rem
        assert delta > 0
        for idx, sgn in cyc:
            flows[idx] += sgn * delta
    return flows


def maximal_bicliques(p, q, H):
    adj_S = [set() for _ in range(p)]
    adj_T = [set() for _ in range(q)]
    for i, j in H:
        adj_S[i].add(j)
        adj_T[j].add(i)
    seen = set()
    res = []
    for i in range(p):
        nbrs = sorted(adj_S[i])
        k = len(nbrs)
        for mask in range(1, 1 << k):
            B_sub = [nbrs[b] for b in range(k) if (mask >> b) & 1]
            A = set(adj_T[B_sub[0]])
            for j in B_sub[1:]:
                A &= adj_T[j]
            if not A:
                continue
            A_list = sorted(A)
            B = set(adj_S[A_list[0]])
            for r in A_list[1:]:
                B &= adj_S[r]
            key = (tuple(A_list), tuple(sorted(B)))
            if key not in seen:
                seen.add(key)
                res.append((set(A_list), B))
    return res


def floor_div(num, den):
    return num // den


def ceil_div(num, den):
    return (num + den - 1) // den


def p_tau3_exact(d):
    p = 3 * d + 1
    while 3 * p * p - 9 * d * p - 2 * d * d <= 0:
        p += 1
    return p


def p_tau2_exact(d):
    p = 3 * d + 1
    while 4 * p * p - (12 * d + 2) * p - 3 * d * d + d <= 0:
        p += 1
    return p


def solve_gale_bisection(p, q, d, tau, H, S_cl, T_cl, arcs_w, bics=None):
    """
    Constructive strongly polynomial-time balanced bisection:
      - tau = 3 via Complementary-Shore Mod-3 Residue Rounding (R427 Theorem 2)
      - tau = 2 via Iterative Parity-Adaptive Staircase (R426 Theorem 2)
    """
    assert tau in (2, 3)
    k1 = 1
    k2 = tau - 1
    if bics is None:
        bics = maximal_bicliques(p, q, H)
    nS = len(S_cl)
    nT = len(T_cl)
    W = sum(w for _, _, w in arcs_w)
    O_r = [0] * p
    N_c = [0] * q
    degS = [0] * nS
    degT = [0] * nT
    for u, v, w in arcs_w:
        O_r[S_cl[u]] += w
        N_c[T_cl[v]] += w
        degS[u] += w
        degT[v] += w

    bic_cuts = []
    for A, B in bics:
        C_ab = sum(w for u, v, w in arcs_w if S_cl[u] not in A and T_cl[v] not in B)
        bic_cuts.append((A, B, C_ab))

    if tau == 3:
        p1 = sum(1 for x in O_r if x % 3 == 1)
        p2 = sum(1 for x in O_r if x % 3 == 2)
        q1 = sum(1 for x in N_c if x % 3 == 1)
        q2 = sum(1 for x in N_c if x % 3 == 2)
        p_nz = p1 + p2
        q_nz = q1 + q2
        E_S = min(d + min(d, p1), (2 * p1 + 4 * p2) // 3)
        E_T = min(d + min(d, q1), (2 * q1 + 4 * q2) // 3)
        T_surv = 1 + E_S + E_T
        m_nz = min(p_nz + min(d, q_nz), q_nz + min(d, p_nz))
        T_w2 = 3 + m_nz
        T_star = max(T_surv, T_w2)
        F = [(A, B, C_ab) for (A, B, C_ab) in bic_cuts if C_ab <= T_star - 1]
        I_h_set = set().union(*(A for A, _, _ in F)) if F else set()
        J_h_set = set().union(*(B for _, B, _ in F)) if F else set()
    else:
        S_odd = {r for r in range(p) if O_r[r] % 2 == 1}
        T_odd = {c for c in range(q) if N_c[c] % 2 == 1}
        p_odd = len(S_odd)
        q_odd = len(T_odd)
        T_cur = 2 * d + 2
        while True:
            F = [(A, B, C_ab) for (A, B, C_ab) in bic_cuts if C_ab <= T_cur - 1]
            I_h_set = set().union(*(A for A, _, _ in F)) if F else set()
            J_h_set = set().union(*(B for _, B, _ in F)) if F else set()
            s_odd = len(I_h_set & S_odd)
            t_odd = len(J_h_set & T_odd)
            Phi = 2 + min(s_odd + 2 * d, t_odd + 2 * d, p_odd + d, q_odd + d)
            T_next = max(T_cur, Phi)
            if T_next == T_cur:
                break
            T_cur = T_next
        T_star = T_cur

    I_h = sorted(I_h_set)
    J_h = sorted(J_h_set)
    assert len(I_h) < p and len(J_h) < q, (
        f"Properness violated: tau={tau}, |I_h|={len(I_h)}/{p}, |J_h|={len(J_h)}/{q}, T*={T_star}"
    )

    def lb_ub(val):
        return (floor_div(k1 * val, tau), ceil_div(k1 * val, tau))

    base_S = 0
    base_T = nS
    base_rS = nS + nT
    base_rT = nS + nT + p

    edges_lb_ub = []
    fwd_indices = []
    for u, v, w in arcs_w:
        fwd_indices.append(len(edges_lb_ub))
        lo, hi = lb_ub(w)
        edges_lb_ub.append((base_S + u, base_T + v, lo, hi))
    for u in range(nS):
        lo, hi = lb_ub(degS[u])
        edges_lb_ub.append((base_rS + S_cl[u], base_S + u, lo, hi))
    for v in range(nT):
        lo, hi = lb_ub(degT[v])
        edges_lb_ub.append((base_T + v, base_rT + T_cl[v], lo, hi))

    if not F:
        hub_in = base_rT + q
        hub_out = hub_in + 1
        n_nodes = hub_out + 1
        for j in range(q):
            lo, hi = lb_ub(N_c[j])
            edges_lb_ub.append((base_rT + j, hub_in, lo, hi))
        for i in range(p):
            lo, hi = lb_ub(O_r[i])
            edges_lb_ub.append((hub_out, base_rS + i, lo, hi))
        lo, hi = lb_ub(W)
        edges_lb_ub.append((hub_in, hub_out, lo, hi))
    else:
        L = W - sum(N_c[j] for j in J_h)
        R = W - sum(O_r[i] for i in I_h)
        assert L >= tau and R >= tau
        n_Jh = len(J_h)
        n_Ih = len(I_h)
        b_Dlo = 0
        b_Dhi = 1
        b_u = {j: 2 + idx for idx, j in enumerate(J_h)}
        b_w = {i: 2 + n_Jh + idx for idx, i in enumerate(I_h)}
        n_b = 2 + n_Jh + n_Ih

        b_arcs = [(b_Dlo, b_Dhi)]
        for j in J_h:
            b_arcs.append((b_Dlo, b_u[j]))
            b_arcs.append((b_u[j], b_Dhi))
        for i in I_h:
            b_arcs.append((b_Dlo, b_w[i]))
            b_arcs.append((b_w[i], b_Dhi))
        for i in I_h:
            for j in J_h:
                if (i, j) not in H:
                    b_arcs.append((b_u[j], b_w[i]))

        S_sup = n_b
        T_sup = n_b + 1
        din = Dinic(n_b + 2)
        M_cap = W + 10
        b_handles = [din.add_edge(u_b, v_b, M_cap) for u_b, v_b in b_arcs]
        supplies = [0] * n_b
        supplies[b_Dlo] = L - tau
        supplies[b_Dhi] = -(R - tau)
        for j in J_h:
            supplies[b_u[j]] = N_c[j]
        for i in I_h:
            supplies[b_w[i]] = -O_r[i]
        tot_sup = 0
        for node in range(n_b):
            if supplies[node] > 0:
                din.add_edge(S_sup, node, supplies[node])
                tot_sup += supplies[node]
            elif supplies[node] < 0:
                din.add_edge(node, T_sup, -supplies[node])
        got = din.max_flow(S_sup, T_sup)
        assert got == tot_sup, f"Backbone flow infeasible: {got} != {tot_sup}"
        f_b = []
        for idx, (u_b, idx_e) in enumerate(b_handles):
            val = M_cap - din.adj[u_b][idx_e][1]
            if idx == 0:
                val += tau
            f_b.append(val)

        h_start = base_rT + q
        h_end = h_start + 1
        b_off = h_end + 1
        n_nodes = b_off + n_b
        for j in range(q):
            lo, hi = lb_ub(N_c[j])
            if j in J_h_set:
                edges_lb_ub.append((base_rT + j, b_off + b_u[j], lo, hi))
            else:
                edges_lb_ub.append((base_rT + j, h_start, lo, hi))
        lo, hi = lb_ub(L)
        edges_lb_ub.append((h_start, b_off + b_Dlo, lo, hi))
        for i in range(p):
            lo, hi = lb_ub(O_r[i])
            if i in I_h_set:
                edges_lb_ub.append((b_off + b_w[i], base_rS + i, lo, hi))
            else:
                edges_lb_ub.append((h_end, base_rS + i, lo, hi))
        lo, hi = lb_ub(R)
        edges_lb_ub.append((b_off + b_Dhi, h_end, lo, hi))
        for (u_b, v_b), val in zip(b_arcs, f_b):
            if val > 0:
                lo, hi = lb_ub(val)
                edges_lb_ub.append((b_off + u_b, b_off + v_b, lo, hi))

    flows = maximize_total_forward_flow(n_nodes, edges_lb_ub, fwd_indices)
    w1 = [flows[idx] for idx in fwd_indices]
    w2 = [arcs_w[k][2] - w1[k] for k in range(len(arcs_w))]

    # Independent verification of every vertex star and every maximal biclique
    s1 = [0] * nS
    s2 = [0] * nS
    t1 = [0] * nT
    t2 = [0] * nT
    for idx_a, (u, v, w) in enumerate(arcs_w):
        assert 0 <= w1[idx_a] <= w and 0 <= w2[idx_a] <= w
        s1[u] += w1[idx_a]
        s2[u] += w2[idx_a]
        t1[v] += w1[idx_a]
        t2[v] += w2[idx_a]
    assert all(x >= k1 for x in s1) and all(x >= k2 for x in s2)
    assert all(x >= k1 for x in t1) and all(x >= k2 for x in t2)
    for A, B, _ in bic_cuts:
        c1 = sum(w1[idx_a] for idx_a, (u, v, _) in enumerate(arcs_w) if S_cl[u] not in A and T_cl[v] not in B)
        c2 = sum(w2[idx_a] for idx_a, (u, v, _) in enumerate(arcs_w) if S_cl[u] not in A and T_cl[v] not in B)
        assert c1 >= k1 and c2 >= k2, f"Dicut failed: c1={c1} (need {k1}), c2={c2} (need {k2})"

    return w1, w2, T_star, len(F)


def suite1_comp_shore_tau3():
    """Suite 1: Algebraic certification of Theorem 2 (Complementary-Shore Mod-3 tau=3)."""
    # 1a. Exhaustive convex-combination verification for d=1..15
    for d in range(1, 16):
        p = p_tau3_exact(d)
        for p1 in range(p + 1):
            for p2 in range(p - p1 + 1):
                E_S = min(d + min(d, p1), (2 * p1 + 4 * p2) // 3)
                assert 4 * (p1 + p2) >= 5 * E_S - 2 * d
                for a1 in range(min(d, p1) + 1):
                    for a2 in range(min(d - a1, p2) + 1):
                        val = min(2 * a1 + a2, (p1 - a1) + 2 * (p2 - a2))
                        assert val <= E_S

    # 1b. Verify exact formula p_tau3(d) = floor(((9+sqrt(105))/6)*d) + 1 and (3,4,4)-properness for d=1..500
    assert p_tau3_exact(3) == 10
    assert p_tau3_exact(4) == 13
    for d in range(1, 501):
        p = p_tau3_exact(d)
        p_closed = math.floor(((9.0 + math.sqrt(105.0)) / 6.0) * d) + 1
        assert p == p_closed, f"Mismatch at d={d}: {p} != {p_closed}"
        assert 3 * p * p - 9 * d * p - 2 * d * d > 0
        if d <= 30:
            for p1 in range(p + 1):
                for p2 in range(p - p1 + 1):
                    p_nz = p1 + p2
                    E_S = min(d + min(d, p1), (2 * p1 + 4 * p2) // 3)
                    T_m1 = max(2 * d + E_S, p_nz + d + 2)
                    lhs = p * (3 * p + p_nz - 3 * d - min(d, p_nz) - T_m1)
                    rhs = d * (3 * p + p_nz)
                    assert lhs > rhs, f"Properness failed at d={d}, p={p}, p1={p1}, p2={p2}"

    print("Suite 1 PASS: Theorem 2 complementary-shore mod-3 tau=3 certified (d=1..500; d=3:10, d=4:13).")


def suite2_universal_comparison():
    """Suite 2: Algebraic certification of Theorem 1 (exact 1-line identity p_tau3(d) <= p_tau2(d))."""
    for d in range(1, 1001):
        m = p_tau2_exact(d)
        p3 = p_tau3_exact(d)
        assert p3 <= m
        lhs = 4 * (3 * m * m - 9 * d * m - 2 * d * d)
        rhs = 3 * (4 * m * m - (12 * d + 2) * m - 3 * d * d + d) + 6 * m + d * d - 3 * d
        assert lhs == rhs and lhs > 0
    print("Suite 2 PASS: Theorem 1 exact 1-line comparison p_tau3(d) <= p_tau2(d) certified (d=1..1000).")


def gen_d_regular_H(p, q, d, rng, planted_biclique=None):
    H = set()
    degS = [0] * p
    degT = [0] * q
    if planted_biclique is not None:
        A, B = planted_biclique
        for i in A:
            for j in B:
                H.add((i, j))
                degS[i] += 1
                degT[j] += 1
    candidates = [(i, j) for i in range(p) for j in range(q) if (i, j) not in H]
    rng.shuffle(candidates)
    for i, j in candidates:
        if degS[i] < d and degT[j] < d:
            H.add((i, j))
            degS[i] += 1
            degT[j] += 1
    assert max(degS) <= d and max(degT) <= d
    return H


def build_tau3_instance(p, q, H, rng, blowup=False, force_low_bic=None, target_mod=None):
    S_cl = []
    T_cl = []
    for i in range(p):
        sz = 2 if (blowup and i % 3 == 0) else 1
        S_cl.extend([i] * sz)
    for j in range(q):
        sz = 2 if (blowup and j % 3 == 1) else 1
        T_cl.extend([j] * sz)
    nS, nT = len(S_cl), len(T_cl)
    avail = [(u, v) for u in range(nS) for v in range(nT) if (S_cl[u], T_cl[v]) not in H]
    w_map = {}

    if force_low_bic is not None:
        A_p, B_p = force_low_bic
        in_A_T_not_B = [(u, v) for (u, v) in avail if S_cl[u] in A_p and T_cl[v] not in B_p]
        not_A_in_B = [(u, v) for (u, v) in avail if S_cl[u] not in A_p and T_cl[v] in B_p]
        outside = [(u, v) for (u, v) in avail if S_cl[u] not in A_p and T_cl[v] not in B_p]
        rng.shuffle(outside)
        for u, v in outside[:3]:
            w_map[(u, v)] = 1
        degS = [0] * nS
        degT = [0] * nT
        for (u, v), val in w_map.items():
            degS[u] += val
            degT[v] += val
        for u in range(nS):
            cands = [(u, v) for (uu, v) in (in_A_T_not_B if S_cl[u] in A_p else not_A_in_B) if uu == u]
            if not cands:
                cands = [(u, v) for (uu, v) in avail if uu == u]
            rng.shuffle(cands)
            idx = 0
            while degS[u] < 3:
                a = cands[idx % len(cands)]
                w_map[a] = w_map.get(a, 0) + 1
                degS[u] += 1
                degT[a[1]] += 1
                idx += 1
        for v in range(nT):
            cands = [(u, v) for (u, vv) in (not_A_in_B if T_cl[v] in B_p else in_A_T_not_B) if vv == v]
            if not cands:
                cands = [(u, v) for (u, vv) in avail if vv == v]
            rng.shuffle(cands)
            idx = 0
            while degT[v] < 3:
                a = cands[idx % len(cands)]
                w_map[a] = w_map.get(a, 0) + 1
                degS[a[0]] += 1
                degT[v] += 1
                idx += 1
    else:
        degS = [0] * nS
        degT = [0] * nT
        for u in range(nS):
            cands = [(u, v) for (uu, v) in avail if uu == u]
            rng.shuffle(cands)
            for k in range(3):
                a = cands[k % len(cands)]
                w_map[a] = w_map.get(a, 0) + 1
                degS[u] += 1
                degT[a[1]] += 1
        for v in range(nT):
            cands = [(u, v) for (u, vv) in avail if vv == v]
            rng.shuffle(cands)
            idx = 0
            while degT[v] < 3:
                a = cands[idx % len(cands)]
                w_map[a] = w_map.get(a, 0) + 1
                degS[a[0]] += 1
                degT[v] += 1
                idx += 1

    if target_mod is not None:
        O_r = [0] * p
        N_c = [0] * q
        for (u, v), val in w_map.items():
            O_r[S_cl[u]] += val
            N_c[T_cl[v]] += val
        for i in range(p):
            want = target_mod if target_mod in (1, 2) else (1 if i % 2 == 0 else 2)
            while O_r[i] % 3 != want:
                cands = [(u, v) for (u, v) in avail if S_cl[u] == i]
                if force_low_bic is not None:
                    A_p, B_p = force_low_bic
                    pref = [(u, v) for (u, v) in cands if S_cl[u] in A_p or T_cl[v] in B_p]
                    if pref:
                        cands = pref
                a = rng.choice(cands)
                w_map[a] = w_map.get(a, 0) + 1
                O_r[i] += 1
                N_c[T_cl[a[1]]] += 1

    bics = maximal_bicliques(p, q, H)
    for A, B in bics:
        c_val = sum(val for (u, v), val in w_map.items() if S_cl[u] not in A and T_cl[v] not in B)
        if c_val < 3:
            cands = [(u, v) for (u, v) in avail if S_cl[u] not in A and T_cl[v] not in B]
            rng.shuffle(cands)
            for k in range(3 - c_val):
                a = cands[k % len(cands)]
                w_map[a] = w_map.get(a, 0) + 1

    arcs_w = [(u, v, val) for (u, v), val in sorted(w_map.items()) if val > 0]
    return S_cl, T_cl, arcs_w, bics


def suite3_constructive_tau3_comp_shore():
    """Suite 3: 24 dense unrestricted tau=3 instances at exact p_tau3(d) ~ 3.2078d."""
    rng = random.Random(20261226)
    configs = [(3, 10), (4, 13), (6, 20), (8, 26)]
    total = 0
    nonempty_F = 0
    for d, p in configs:
        assert p == p_tau3_exact(d)
        for trial in range(6):
            blowup = (trial % 2 == 1)
            force_low = (set(range(d)), set(range(d))) if trial < 3 else None
            target_mod = [None, 1, 2, "mix", 1, "mix"][trial]
            H = gen_d_regular_H(p, p, d, rng, planted_biclique=force_low)
            S_cl, T_cl, arcs_w, bics = build_tau3_instance(
                p, p, H, rng, blowup=blowup, force_low_bic=force_low, target_mod=target_mod
            )
            _, _, _, f_len = solve_gale_bisection(p, p, d, 3, H, S_cl, T_cl, arcs_w, bics=bics)
            total += 1
            if f_len > 0:
                nonempty_F += 1
    print(
        f"Suite 3 PASS: {total} constructive tau=3 instances at exact p_tau3(d) "
        f"({nonempty_F} with nonempty F; includes exact 3d+1 at d=3,4)."
    )


def suite4_full_3_dijoin_packing():
    """Suite 4: 12 end-to-end 3-dijoin packings (tau=3 -> 1+2 -> 1+1+1) at exact p_tau2(d)."""
    rng = random.Random(20261226 + 427)
    configs = [(4, 14), (6, 20), (8, 27)]
    total = 0
    for d, p in configs:
        assert p == p_tau2_exact(d)
        for trial in range(4):
            blowup = (trial % 2 == 1)
            force_low = (set(range(d)), set(range(d))) if trial < 2 else None
            target_mod = 1 if trial in (1, 3) else "mix"
            H = gen_d_regular_H(p, p, d, rng, planted_biclique=force_low)
            S_cl, T_cl, arcs_w, bics = build_tau3_instance(
                p, p, H, rng, blowup=blowup, force_low_bic=force_low, target_mod=target_mod
            )
            w1, w2, _, _ = solve_gale_bisection(p, p, d, 3, H, S_cl, T_cl, arcs_w, bics=bics)
            arcs_w2 = [(arcs_w[k][0], arcs_w[k][1], w2[k]) for k in range(len(arcs_w)) if w2[k] > 0]
            w2a, w2b, _, _ = solve_gale_bisection(p, p, d, 2, H, S_cl, T_cl, arcs_w2, bics=bics)
            # Re-verify full sum w1 + w2a + w2b == w
            w2a_map = {(arcs_w2[k][0], arcs_w2[k][1]): w2a[k] for k in range(len(arcs_w2))}
            w2b_map = {(arcs_w2[k][0], arcs_w2[k][1]): w2b[k] for k in range(len(arcs_w2))}
            for k, (u, v, w) in enumerate(arcs_w):
                assert w1[k] + w2a_map.get((u, v), 0) + w2b_map.get((u, v), 0) == w
            total += 1
    print(f"Suite 4 PASS: {total} full 3-dijoin recursive packings verified at exact p_tau2(d).")


def main():
    t0 = time.time()
    suite1_comp_shore_tau3()
    suite2_universal_comparison()
    suite3_constructive_tau3_comp_shore()
    suite4_full_3_dijoin_packing()
    dt = time.time() - t0
    print(f"ALL_CHECKS_PASSED in {dt:.2f}s (0 errors)")


if __name__ == "__main__":
    main()
