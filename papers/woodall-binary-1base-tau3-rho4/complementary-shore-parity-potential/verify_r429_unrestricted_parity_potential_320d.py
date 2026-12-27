#!/usr/bin/env python3
"""
Standalone zero-dependency verification script for R429:
  Parity-Aware Telescoping Potential Thresholding for Unrestricted Bounded-Degree
  Deletions in Woodall's Conjecture: Breaking (3/2+sqrt(3))d to ((9+sqrt(105))/6)d
  for All tau >= 1 and ((3+sqrt(11))/2)d for tau = 2.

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


def p_tau2_new(d):
    return (3 * d + math.isqrt(11 * d * d + 4 * d)) // 2 + 1


def p_tau3_exact(d):
    return (9 * d + math.isqrt(105 * d * d)) // 6 + 1


def compute_tau(p, q, S_cl, T_cl, arcs_w, bics):
    nS = len(S_cl)
    nT = len(T_cl)
    degS = [0] * nS
    degT = [0] * nT
    for u, v, w in arcs_w:
        degS[u] += w
        degT[v] += w
    best = min(min(degS), min(degT))
    for A, B in bics:
        c = sum(w for u, v, w in arcs_w if S_cl[u] not in A and T_cl[v] not in B)
        if c < best:
            best = c
    return best


def solve_gale_bisection(p, q, d, tau, H, S_cl, T_cl, arcs_w, bics=None):
    assert tau >= 2
    if tau == 2:
        k1, k2 = 1, 1
    elif tau == 3:
        k1, k2 = 1, 2
    else:
        k1 = tau // 2
        k2 = tau - k1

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

    if tau == 2:
        S_odd = {r for r in range(p) if O_r[r] % 2 == 1}
        T_odd = {c for c in range(q) if N_c[c] % 2 == 1}
        p_odd = len(S_odd)
        q_odd = len(T_odd)
        T_cur = 2 * d + 2
        steps = 0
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
            steps += 1
        T_star = T_cur
    elif tau == 3:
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
        steps = 0
    else:
        if tau % 2 == 0:
            T_star = 2 * d + tau
        else:
            T_1 = ceil_div(tau * (k1 - 1) + 1 + 2 * d * (tau - 1), k1)
            T_2 = ceil_div(tau * (k2 - 1) + 1 + (2 * d + 1) * (tau - 1), k2)
            T_star = max(T_1, T_2)
        F = [(A, B, C_ab) for (A, B, C_ab) in bic_cuts if C_ab <= T_star - 1]
        I_h_set = set().union(*(A for A, _, _ in F)) if F else set()
        J_h_set = set().union(*(B for _, B, _ in F)) if F else set()
        steps = 0

    I_h = sorted(I_h_set)
    J_h = sorted(J_h_set)
    assert len(I_h) < p and len(J_h) < q, (
        f"Properness violated: tau={tau}, d={d}, |I_h|={len(I_h)}/{p}, |J_h|={len(J_h)}/{q}, T*={T_star}"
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
    assert all(x >= 0 for x in w1) and all(x >= 0 for x in w2)

    arcs_1 = [(arcs_w[k][0], arcs_w[k][1], w1[k]) for k in range(len(arcs_w))]
    arcs_2 = [(arcs_w[k][0], arcs_w[k][1], w2[k]) for k in range(len(arcs_w))]
    tau1 = compute_tau(p, q, S_cl, T_cl, arcs_1, bics)
    tau2 = compute_tau(p, q, S_cl, T_cl, arcs_2, bics)
    assert tau1 >= k1 and tau2 >= k2
    return arcs_1, arcs_2, {"T_star": T_star, "num_F": len(F), "steps": steps}


def recursive_pack(p, q, d, tau, H, S_cl, T_cl, arcs_w, bics):
    if tau == 1:
        assert compute_tau(p, q, S_cl, T_cl, arcs_w, bics) >= 1
        return [arcs_w]
    a1, a2, _ = solve_gale_bisection(p, q, d, tau, H, S_cl, T_cl, arcs_w, bics=bics)
    k1 = 1 if tau in (2, 3) else (tau // 2)
    k2 = tau - k1
    return recursive_pack(p, q, d, k1, H, S_cl, T_cl, a1, bics) + recursive_pack(
        p, q, d, k2, H, S_cl, T_cl, a2, bics
    )


def verify_suite_1_potential_and_algebra():
    pot_checks = 0
    dp_checks = 0
    for d in range(3, 21):
        for x in range(1, 2 * d + 3):
            p_odd = d + x
            if x >= d:
                psi = [0] * (p_odd + 1)
                for i in range(1, p_odd + 1):
                    psi[i] = psi[i - 1] + min(d, i) + min(i - 1, x)
                expected_end = (d * (d + 1) + x * (x - 1)) // 2 + 2 * d * x
            else:
                psi = [s * s if s <= x else x * x + (s - x) * (d + x) for s in range(p_odd + 1)]
                expected_end = d * d + d * x + x * x
            assert psi[p_odd] == expected_end
            for a in range(p_odd + 1):
                for b in range(a, p_odd + 1):
                    pot_checks += 1
                    assert psi[b] - psi[a] >= (b - a) * (min(d, b) + min(a, x))

            if d <= 15:
                dp = [-10**18] * (p_odd + 1)
                dp[0] = 0
                for s_prev in range(p_odd):
                    for s_cur in range(s_prev + 1, p_odd + 1):
                        val = dp[s_prev] + (s_cur - s_prev) * (min(d, s_cur) + min(s_prev, x))
                        if val > dp[s_cur]:
                            dp[s_cur] = val
                assert dp[p_odd] == expected_end
                dp_checks += 1

    # Verify exact integer thresholds and dominance p_tau2_new(d) <= p_tau3(d) for d = 3..500
    for d in range(3, 501):
        p2 = p_tau2_new(d)
        assert 2 * p2 * p2 - 6 * d * p2 - d * d - 2 * d > 0
        assert 2 * (p2 - 1) * (p2 - 1) - 6 * d * (p2 - 1) - d * d - 2 * d <= 0
        p3 = p_tau3_exact(d)
        assert 3 * p3 * p3 - 9 * d * p3 - 2 * d * d > 0
        assert 3 * (p3 - 1) * (p3 - 1) - 9 * d * (p3 - 1) - 2 * d * d <= 0
        assert p2 <= p3, f"Dominance failed at d={d}: {p2} > {p3}"
        # Verify one-line algebraic identity
        m = p3
        assert 3 * (2 * m * m - 6 * d * m - d * d - 2 * d) == 2 * (3 * m * m - 9 * d * m - 2 * d * d) + d * (d - 6)

    # Explicitly verify Pell-integer boundary case d = 36 (11*36^2 + 4*36 = 14400 = 120^2, root = 114 -> p2 = 115)
    assert p_tau2_new(36) == 115
    assert 2 * 114 * 114 - 6 * 36 * 114 - 36 * 36 - 2 * 36 == 0
    assert 2 * 115 * 115 - 6 * 36 * 115 - 36 * 36 - 2 * 36 > 0

    return {"pot_checks": pot_checks, "dp_checks": dp_checks, "d_range": "3..500"}


def make_unrestricted_graph(p, q, d, mode, rng):
    H = set()
    degS = [0] * p
    degT = [0] * q

    def add_e(i, j):
        if (i, j) not in H and degS[i] < d and degT[j] < d:
            H.add((i, j))
            degS[i] += 1
            degT[j] += 1

    if mode == "dense_intermediate_bicliques":
        # Deliberately pack intermediate bicliques K_{d-1, 2} and K_{2, d-1} (NOT half-gap-free!) + K_{d,d}
        for i in range(d):
            for j in range(d):
                add_e(i, j)
        r0, c0 = d, d
        while r0 + (d - 1) <= p and c0 + 2 <= q:
            for i in range(r0, r0 + d - 1):
                for j in range(c0, c0 + 2):
                    add_e(i, j)
            r0 += d - 1
            c0 += 2
        pairs = [(i, j) for i in range(p) for j in range(q) if (i, j) not in H]
        rng.shuffle(pairs)
        for i, j in pairs:
            add_e(i, j)
    elif mode == "circulant":
        for i in range(p):
            for off in range(d):
                add_e(i, (i + off) % q)
    else:
        pairs = [(i, j) for i in range(p) for j in range(q)]
        rng.shuffle(pairs)
        for i, j in pairs:
            add_e(i, j)
    return H


def build_weighted_instance(p, q, d, tau, H, rng, cluster_blowup=True):
    S_cl, T_cl = [], []
    for r in range(p):
        sz = rng.choice([1, 1, 2]) if cluster_blowup else 1
        S_cl.extend([r] * sz)
    for c in range(q):
        sz = rng.choice([1, 1, 2]) if cluster_blowup else 1
        T_cl.extend([c] * sz)
    nS, nT = len(S_cl), len(T_cl)
    bics = maximal_bicliques(p, q, H)
    arcs = [(u, v) for u in range(nS) for v in range(nT) if (S_cl[u], T_cl[v]) not in H]
    arc_w = {e: 0 for e in arcs}
    degS = [0] * nS
    degT = [0] * nT
    adj_u = [[] for _ in range(nS)]
    adj_v = [[] for _ in range(nT)]
    for u, v in arcs:
        adj_u[u].append(v)
        adj_v[v].append(u)

    tight_A, tight_B = set(), set()
    if bics:
        bics_sorted = sorted(bics, key=lambda ab: len(ab[0]) + len(ab[1]), reverse=True)
        tight_A, tight_B = bics_sorted[0]

    in_tight = [(u, v) for (u, v) in arcs if S_cl[u] in tight_A or T_cl[v] in tight_B]
    out_tight = [(u, v) for (u, v) in arcs if S_cl[u] not in tight_A and T_cl[v] not in tight_B]
    rng.shuffle(out_tight)
    for idx in range(tau):
        e = out_tight[idx % len(out_tight)]
        arc_w[e] += 1
        degS[e[0]] += 1
        degT[e[1]] += 1

    in_u = [[] for _ in range(nS)]
    in_v = [[] for _ in range(nT)]
    for u, v in in_tight:
        in_u[u].append(v)
        in_v[v].append(u)

    for u in range(nS):
        while degS[u] < tau:
            v = rng.choice(in_u[u] if in_u[u] else adj_u[u])
            arc_w[(u, v)] += 1
            degS[u] += 1
            degT[v] += 1
    for v in range(nT):
        while degT[v] < tau:
            u = rng.choice(in_v[v] if in_v[v] else adj_v[v])
            arc_w[(u, v)] += 1
            degS[u] += 1
            degT[v] += 1

    if tau in (2, 3):
        for r in range(p):
            us = [u for u in range(nS) if S_cl[u] == r]
            if sum(degS[u] for u in us) % tau == 0:
                u = rng.choice(us)
                v = rng.choice(in_u[u] if in_u[u] else adj_u[u])
                arc_w[(u, v)] += 1
                degS[u] += 1
                degT[v] += 1

    for A, B in bics:
        c = sum(w for (u, v), w in arc_w.items() if S_cl[u] not in A and T_cl[v] not in B)
        if c < tau:
            elig = [(u, v) for (u, v) in arcs if S_cl[u] not in A and T_cl[v] not in B]
            for _ in range(tau - c):
                arc_w[rng.choice(elig)] += 1

    arcs_w = [(u, v, w) for (u, v), w in arc_w.items() if w > 0]
    actual_tau = compute_tau(p, q, S_cl, T_cl, arcs_w, bics)
    assert actual_tau >= tau
    return S_cl, T_cl, arcs_w, bics, actual_tau


def verify_suite_2_unrestricted_tau2(rng):
    configs = [(3, 10), (4, 13), (7, 23), (10, 32)]
    modes = ["dense_intermediate_bicliques", "circulant", "random_dreg"]
    tested = 0
    nonempty_F = 0
    for d, p in configs:
        assert p == p_tau2_new(d)
        for mode in modes:
            H = make_unrestricted_graph(p, p, d, mode, rng)
            S_cl, T_cl, arcs_w, bics, actual_tau = build_weighted_instance(
                p, p, d, 2, H, rng, cluster_blowup=(d <= 7)
            )
            a1, a2, info = solve_gale_bisection(p, p, d, actual_tau, H, S_cl, T_cl, arcs_w, bics=bics)
            if info["num_F"] > 0:
                nonempty_F += 1
            dijoins = recursive_pack(p, p, d, actual_tau, H, S_cl, T_cl, arcs_w, bics)
            assert len(dijoins) == actual_tau
            orig_map = {(u, v): w for u, v, w in arcs_w}
            sum_map = {e: 0 for e in orig_map}
            for dj in dijoins:
                assert compute_tau(p, p, S_cl, T_cl, dj, bics) >= 1
                for u, v, w in dj:
                    sum_map[(u, v)] += w
            assert sum_map == orig_map
            tested += 1
    return {"tested": tested, "nonempty_F": nonempty_F}


def verify_suite_3_universal_all_tau(rng):
    configs = [(3, 10), (4, 13), (7, 23), (8, 26)]
    tested = 0
    nonempty_F = 0
    for d, p in configs:
        assert p == p_tau3_exact(d)
        for tau in (2, 3, 4, 5):
            mode = "dense_intermediate_bicliques" if tau % 2 == 0 else "circulant"
            H = make_unrestricted_graph(p, p, d, mode, rng)
            S_cl, T_cl, arcs_w, bics, actual_tau = build_weighted_instance(
                p, p, d, tau, H, rng, cluster_blowup=(d <= 4)
            )
            _, _, info = solve_gale_bisection(p, p, d, actual_tau, H, S_cl, T_cl, arcs_w, bics=bics)
            if info["num_F"] > 0:
                nonempty_F += 1
            dijoins = recursive_pack(p, p, d, actual_tau, H, S_cl, T_cl, arcs_w, bics)
            assert len(dijoins) == actual_tau
            orig_map = {(u, v): w for u, v, w in arcs_w}
            sum_map = {e: 0 for e in orig_map}
            for dj in dijoins:
                assert compute_tau(p, p, S_cl, T_cl, dj, bics) >= 1
                for u, v, w in dj:
                    sum_map[(u, v)] += w
            assert sum_map == orig_map
            tested += 1
    return {"tested": tested, "nonempty_F": nonempty_F}


def main():
    t0 = time.time()
    rng = random.Random(20261228)
    print("=== R429 Verification Suite (Seed 20261228) ===")
    print("Lean 4 Formalization Status: Unformalized.")

    s1 = verify_suite_1_potential_and_algebra()
    print(
        f"[Suite 1 PASS] Telescoping Potential & Algebraic Dominance:\n"
        f"  {s1['pot_checks']} potential pairs (a<=b) verified (d=3..20), "
        f"{s1['dp_checks']} exact DP matches (d=3..15), "
        f"dominance p_tau2_new(d) <= p_tau3(d) & Pell boundary d=36->115 verified (d={s1['d_range']})"
    )

    s2 = verify_suite_2_unrestricted_tau2(rng)
    print(
        f"[Suite 2 PASS] Completely Unrestricted tau=2 at Exact p_tau2_new(d) ((d,p) in {{(3,10),(4,13),(7,23),(10,32)}}):\n"
        f"  {s2['tested']} full packings verified (nonempty F(T*): {s2['nonempty_F']}/{s2['tested']})"
    )

    s3 = verify_suite_3_universal_all_tau(rng)
    print(
        f"[Suite 3 PASS] Universal Completely Unrestricted All-tau (tau in {{2,3,4,5}}) at Exact p_tau3(d) ((d,p) in {{(3,10),(4,13),(7,23),(8,26)}}):\n"
        f"  {s3['tested']} full recursive packings verified (nonempty F(T*): {s3['nonempty_F']}/{s3['tested']})"
    )

    elapsed = time.time() - t0
    print(f"Elapsed: {elapsed:.2f}s")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
