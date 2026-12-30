#!/usr/bin/env python3
"""
Exact zero-floating-point, pure-stdlib verifier for Woodall Round 21 (G2-01):
  Advances adjacent-capacity and global integrality constraints on the 292
  surviving m = 6, Type L, Q != empty templates (981 states; recorded in
  justsomepaper/main c00d033d). Does NOT repeat the R20 31-subset or Thm 16/17
  audits.

  1. Theorem 18 (Exact Global C-Exclusion on W_all at m = 6, Q != empty):
       - Exhaustively audits ALL 9,656 (n_4, c_4, a, c_W) tuples with
         c_4 + c_3 >= 1 passing the global sink-rank bound n_3 + n_4 - (c_3 + c_4) <= 15.
       - Every single one is eliminated (rem_Wall < 6: 222, q_from_W > rem_Q: 6,244,
         sum(lo_e) > rem_n2_max: 26, joint (W_all, Q) DP: 3,164, survived: 0).
       - Consequently ALL 292/292 surviving tuples (981/981 states) satisfy
         W_all intersect C = empty (c_4 = 0, c_W = (0,0,0,0)), forcing
         c_2 + c_rem = 2 inside S \ W_all.

  2. Adjacent-Capacity & Global Integrality Audits on all 292 / 981:
       - Global simple-digraph X_p -> T_rem lower bound summed against
         4|T_rem| - 5(b_0 + n_1) plus per-pair X_p -> T_rem <= (1+e_p)|T_rem|:
         292/292 tuples (981/981 states) feasible.
       - Exact 30-node pure-integer Dinic circulation with simultaneous lower
         bounds (W_all -> T_p, Q -> T_p, Q -> T_l^diff) and all simple-digraph
         box upper bounds: 292/292 tuples (981/981 states) feasible.
       - Honest conclusion: class-level integer network flow cannot eliminate
         any of the 292 templates; further reduction at m = 6 requires
         vertex-level realization or ACZ structural constraints beyond class flow.

  3. Exact Structural Atlas of the 981 surviving states:
       - W_all residual slack rem(W_all) - sum_p req_pair(p; W_all) in {0, 1, 2}
         (0: 651, 1: 236, 2: 94).
       - Exact (c_2, c_rem), (b_0 + n_1, c_2), |T_rem|, and n_3 + n_4 distributions.

Scope: Surviving templates (292 tuples / 981 states) are NECESSARY conditions
ONLY, NOT constructions. Does NOT claim global non-existence. General Woodall
tau = nu remains strictly OPEN.
"""

import time
from collections import Counter, deque

K = 4
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
OPP = {
    (0, 1): (2, 3),
    (0, 2): (1, 3),
    (0, 3): (1, 2),
    (1, 2): (0, 3),
    (1, 3): (0, 2),
    (2, 3): (0, 1),
}
SUBSETS_1 = list(range(16, 32))


def req_Q_from_Wl(a_l, c_l):
    if a_l == 0:
        return 0
    t_diff = a_l + c_l
    b1 = t_diff * (K - a_l) if a_l < K else 0
    b2 = 1
    b3 = K * t_diff - (K + 1) * a_l
    return max(b1, b2, b3)


def req_Q_from_pair(e, cv, a_l1, a_l2):
    t_priv = e + cv + 1
    y_sz = 1 + e + a_l1 + a_l2
    b1 = t_priv * (K - y_sz) if y_sz < K else 0
    b3 = K * t_priv - (K + 1) * y_sz
    return max(b1, b3)


def req_Wall_from_pair_Qne(e, cv):
    t_priv = e + cv + 1
    b1 = t_priv * (K - 1 - e) if e <= K - 2 else 0
    b2 = 1
    b3 = K * t_priv - (K + 1) * (1 + e)
    return max(b1, b2, b3)


def req_priv_pair_uQ1(e, cv, a_l1, a_l2, n4, u1, u2):
    t_priv = e + cv + 1
    y_sz = 1 + e + (a_l1 if not u1 else 0) + (a_l2 if not u2 else 0)
    b1 = t_priv * (K - y_sz) if y_sz < K else 0
    b2 = 1 if (u1 and u2) else 0
    b3 = K * t_priv - (K + 1) * y_sz
    return max(b1, b2, b3)


def x_to_trem_min(e, cv):
    t_p = e + cv + 1
    cap_xp_tp = min(5 * (1 + e), (1 + e) * t_p, 4 * t_p)
    return 5 * (1 + e) - cap_xp_tp


def dinic_max_flow(n, src, snk, adj_cap):
    graph = [[] for _ in range(n)]
    caps = {}
    for (u, v_), c in adj_cap.items():
        if c <= 0:
            continue
        if (u, v_) not in caps:
            graph[u].append(v_)
            graph[v_].append(u)
            caps[(u, v_)] = c
            caps[(v_, u)] = 0
        else:
            caps[(u, v_)] += c
    flow = 0
    while True:
        lvl = [-1] * n
        lvl[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v_ in graph[u]:
                if lvl[v_] < 0 and caps[(u, v_)] > 0:
                    lvl[v_] = lvl[u] + 1
                    q.append(v_)
        if lvl[snk] < 0:
            break
        it = [0] * n

        def dfs(u, f):
            if u == snk or f == 0:
                return f
            while it[u] < len(graph[u]):
                v_ = graph[u][it[u]]
                if lvl[v_] == lvl[u] + 1 and caps[(u, v_)] > 0:
                    pushed = dfs(v_, min(f, caps[(u, v_)]))
                    if pushed > 0:
                        caps[(u, v_)] -= pushed
                        caps[(v_, u)] += pushed
                        return pushed
                it[u] += 1
            return 0

        while True:
            pushed = dfs(src, 10**9)
            if pushed == 0:
                break
            flow += pushed
    return flow


def feasible_circulation_with_lbs(n4, a, b0_n1, t_rem, e_vec, c_vec):
    """
    Exact 30-node pure-integer circulation with simultaneous lower bounds:
      - 0..3:   A_0..A_3 (sup = 5*a[l])
      - 4:      Q        (sup = 4 + n4)
      - 5..10:  X_0..X_5 (sup = 5*(1+e_p))
      - 11..16: W_0..W_5 (collects A_{l1}, A_{l2}, Q -> T_p to enforce W_all -> T_p >= lb_W)
      - 17..20: T_0..T_3_diff (dem = 4*a[l])
      - 21..26: T_0..T_5_priv (dem = 4*t_p)
      - 27:     T_rem         (dem = 4*t_rem - 5*b0_n1)
      - 28: src, 29: snk
    All arcs carry simple-digraph box upper bounds |X|*|Y|.
    """
    N = 30
    src, snk = 28, 29
    bal = [0] * N
    for l in range(4):
        bal[l] += 5 * a[l]
        bal[17 + l] -= 4 * a[l]
    bal[4] += 4 + n4
    for pi in range(6):
        t_p = e_vec[pi] + c_vec[pi] + 1
        bal[5 + pi] += 5 * (1 + e_vec[pi])
        bal[21 + pi] -= 4 * t_p
    d_rem = 4 * t_rem - 5 * b0_n1
    if d_rem < 0:
        return False
    bal[27] -= d_rem

    edges = {}

    def add_edge(u, v_, lb, ub):
        if lb > ub:
            return False
        if lb > 0:
            bal[u] -= lb
            bal[v_] += lb
        if ub > lb:
            edges[(u, v_)] = edges.get((u, v_), 0) + (ub - lb)
        return True

    for l in range(4):
        if a[l] == 0:
            continue
        lb_q = req_Q_from_Wl(a[l], 0)
        if not add_edge(4, 17 + l, lb_q, n4 * a[l]):
            return False
        if not add_edge(l, 17 + l, 0, a[l] * a[l]):
            return False
        if not add_edge(l, 27, 0, a[l] * t_rem):
            return False
    if not add_edge(4, 27, 0, n4 * t_rem):
        return False

    for pi, p in enumerate(PAIRS):
        l1, l2 = OPP[p]
        e, cv = e_vec[pi], c_vec[pi]
        t_p = e + cv + 1
        lb_W = req_priv_pair_uQ1(e, cv, a[l1], a[l2], n4, 1, 1)
        lb_Q = req_Q_from_pair(e, cv, a[l1], a[l2])
        if a[l1] > 0:
            if not add_edge(l1, 11 + pi, 0, a[l1] * t_p):
                return False
        if a[l2] > 0:
            if not add_edge(l2, 11 + pi, 0, a[l2] * t_p):
                return False
        if not add_edge(4, 11 + pi, lb_Q, n4 * t_p):
            return False
        if not add_edge(11 + pi, 21 + pi, lb_W, 4 * t_p):
            return False
        if not add_edge(5 + pi, 21 + pi, 0, min(5 * (1 + e), (1 + e) * t_p)):
            return False
        if not add_edge(5 + pi, 27, 0, (1 + e) * t_rem):
            return False

    tot = 0
    for i in range(28):
        if bal[i] > 0:
            edges[(src, i)] = bal[i]
            tot += bal[i]
        elif bal[i] < 0:
            edges[(i, snk)] = -bal[i]
    return dinic_max_flow(N, src, snk, edges) == tot


def verify_thm18_c_exclusion():
    m = 6
    max_n = 4 * m - 6
    C_sz = m - 4
    R_sz = 3 * (m - 1)
    c_pos_total = 0
    die_remQ = 0
    die_remWall = 0
    die_qfromW = 0
    die_loe = 0
    die_dp = 0
    surv = 0

    for n4 in [1] + list(range(4, max_n + 1)):
        c4_max = 0 if n4 == 1 else min(C_sz, 1 + n4 // K)
        for c4 in range(0, c4_max + 1):
            rem_Q = 4 + n4 - 4 * c4
            valid_a = list(range(0, max_n - n4 + 1)) if n4 >= 4 else [0] + list(range(3, max_n - n4 + 1))
            for i0, a0 in enumerate(valid_a):
                if n4 == 1 and a0 < 3:
                    continue
                for a1 in valid_a[: i0 + 1]:
                    if a0 + a1 + n4 > max_n:
                        continue
                    for a2 in valid_a:
                        if a2 > a1 or a0 + a1 + a2 + n4 > max_n:
                            continue
                        for a3 in valid_a:
                            if a3 > a2:
                                continue
                            n3 = a0 + a1 + a2 + a3
                            if n3 + n4 > max_n:
                                continue
                            a = (a0, a1, a2, a3)

                            def enum_cw(idx, rem_c, cur):
                                if idx == 4:
                                    yield tuple(cur)
                                    return
                                if n4 == 1 and a[idx] == 0:
                                    cur.append(0)
                                    yield from enum_cw(idx + 1, rem_c, cur)
                                    cur.pop()
                                else:
                                    hi = min(rem_c, a[idx], 1 + (a[idx] + n4) // K - c4)
                                    if hi < 0:
                                        return
                                    for val in range(0, hi + 1):
                                        cur.append(val)
                                        yield from enum_cw(idx + 1, rem_c - val, cur)
                                        cur.pop()

                            for cw in enum_cw(0, C_sz - c4, []):
                                c3 = sum(cw)
                                if c4 + c3 == 0:
                                    continue
                                if n3 + n4 - (c3 + c4) > R_sz:
                                    continue
                                c_pos_total += 1
                                if rem_Q < 0:
                                    die_remQ += 1
                                    continue
                                rem_Wall = 4 + n3 + n4 - 4 * (c3 + c4)
                                if rem_Wall < 6:
                                    die_remWall += 1
                                    continue
                                q_reqs = [req_Q_from_Wl(a[l], cw[l]) for l in range(4)]
                                if sum(q_reqs) > rem_Q:
                                    die_qfromW += 1
                                    continue
                                lo_e = [max(0, K - 1 - (a[OPP[p][0]] + a[OPP[p][1]] + n4)) for p in PAIRS]
                                rem_n2_max = max_n - n3 - n4
                                if sum(lo_e) > rem_n2_max:
                                    die_loe += 1
                                    continue
                                rem_Q_left = rem_Q - sum(q_reqs)
                                ok_dp = False
                                for n2 in range(sum(lo_e), rem_n2_max + 1):
                                    b0_n1 = rem_n2_max - n2
                                    c2_lo = max(0, C_sz - c3 - c4 - b0_n1)
                                    c2_hi = min(n2, C_sz - c3 - c4)
                                    for c2 in range(c2_lo, c2_hi + 1):
                                        t_rem = 5 * m - (5 + n2 + c2 + n3 + c3 + n4 + c4)
                                        if t_rem < 0:
                                            continue
                                        if b0_n1 >= 1 and (t_rem < 5 or 5 * b0_n1 > 4 * t_rem):
                                            continue
                                        dp = {(0, 0, 0): 0}
                                        for pi, p in enumerate(PAIRS):
                                            l1, l2 = OPP[p]
                                            ndp = {}
                                            rem_min_e = sum(lo_e[j] for j in range(pi + 1, 6))
                                            for (se, sc, uQ), uW in dp.items():
                                                e_hi = n2 - se - rem_min_e
                                                for e in range(lo_e[pi], e_hi + 1):
                                                    c_hi = min(e, c2 - sc)
                                                    for cv in range(0, c_hi + 1):
                                                        nw = uW + req_Wall_from_pair_Qne(e, cv)
                                                        if nw > rem_Wall:
                                                            continue
                                                        nq = uQ + req_Q_from_pair(e, cv, a[l1], a[l2])
                                                        if nq > rem_Q_left:
                                                            continue
                                                        key = (se + e, sc + cv, nq)
                                                        if key not in ndp or nw < ndp[key]:
                                                            ndp[key] = nw
                                            dp = ndp
                                            if not dp:
                                                break
                                        if any(se == n2 and sc == c2 for (se, sc, _uQ) in dp):
                                            ok_dp = True
                                            break
                                    if ok_dp:
                                        break
                                if not ok_dp:
                                    die_dp += 1
                                else:
                                    surv += 1

    assert (c_pos_total, die_remQ, die_remWall, die_qfromW, die_loe, die_dp, surv) == (
        9656,
        0,
        222,
        6244,
        26,
        3164,
        0,
    )
    print(
        f"[PASS] Theorem 18 (W_all intersect C = empty at m=6, Q!=empty): "
        f"{c_pos_total} tuples with c4+c3>=1 audited -> "
        f"rem_Wall<6: {die_remWall}, q_from_W>rem_Q: {die_qfromW}, "
        f"sum(lo_e)>rem: {die_loe}, joint DP: {die_dp}, SURVIVED: {surv}"
    )


def verify_292_adjacent_and_integrality():
    m = 6
    max_n = 4 * m - 6
    C_sz = m - 4
    R_sz = 3 * (m - 1)

    tup_292 = 0
    tup_trem = 0
    tup_dinic = 0
    st_292 = 0
    st_trem = 0
    st_dinic = 0

    slack_dist = Counter()
    c_split_dist = Counter()
    b0_c2_dist = Counter()
    t_rem_dist = Counter()
    n3_n4_dist = Counter()
    b0_zero_only_tuples = 0
    b0_pos_tuples = 0

    for n4 in [1] + list(range(4, max_n + 1)):
        valid_a = [0] + list(range(3, max_n - n4 + 1)) if n4 == 1 else list(range(0, max_n - n4 + 1))
        rem_Q = 4 + n4
        for i0, a0 in enumerate(valid_a):
            if n4 == 1 and a0 < 3:
                continue
            for a1 in valid_a[: i0 + 1]:
                if a0 + a1 + n4 > max_n:
                    continue
                for a2 in valid_a:
                    if a2 > a1 or a0 + a1 + a2 + n4 > max_n:
                        continue
                    for a3 in valid_a:
                        if a3 > a2:
                            continue
                        n3 = a0 + a1 + a2 + a3
                        if n3 + n4 > max_n or n3 + n4 > R_sz:
                            continue
                        a = (a0, a1, a2, a3)
                        rem_Wall = 4 + n3 + n4
                        if rem_Wall < 6:
                            continue
                        q_reqs = [req_Q_from_Wl(a[l], 0) for l in range(4)]
                        if sum(q_reqs) > rem_Q:
                            continue
                        lo_e = [max(0, K - 1 - (a[OPP[p][0]] + a[OPP[p][1]] + n4)) for p in PAIRS]
                        rem_n2_max = max_n - n3 - n4
                        if sum(lo_e) > rem_n2_max:
                            continue
                        cap_1 = [rem_Q + sum(a[l] for l in range(4) if (mask >> l) & 1) for mask in SUBSETS_1]
                        breq_1 = [sum(q_reqs[l] for l in range(4) if not ((mask >> l) & 1)) for mask in SUBSETS_1]

                        ok_tup = False
                        ok_trem_tup = False
                        ok_dinic_tup = False
                        has_b0_pos = False

                        for n2 in range(sum(lo_e), rem_n2_max + 1):
                            b0_n1 = rem_n2_max - n2
                            c2_lo = max(0, C_sz - b0_n1)
                            c2_hi = min(n2, C_sz)
                            for c2 in range(c2_lo, c2_hi + 1):
                                t_rem = 5 * m - (5 + n2 + c2 + n3 + n4)
                                if t_rem < 0:
                                    continue
                                if b0_n1 >= 1 and (t_rem < 5 or 5 * b0_n1 > 4 * t_rem):
                                    continue
                                cap_trem = 4 * t_rem - 5 * b0_n1
                                wit = [None]
                                found_trem = [False]
                                found_dinic = [False]

                                def bt(idx, rem_e, rem_c, used_all, used_trem, e_vec, c_vec):
                                    if found_trem[0] and found_dinic[0]:
                                        return
                                    if idx == 6:
                                        if rem_e != 0 or rem_c != 0:
                                            return
                                        for si, mask in enumerate(SUBSETS_1):
                                            req = breq_1[si]
                                            for pi, p in enumerate(PAIRS):
                                                l1, l2 = OPP[p]
                                                req += req_priv_pair_uQ1(
                                                    e_vec[pi],
                                                    c_vec[pi],
                                                    a[l1],
                                                    a[l2],
                                                    n4,
                                                    (mask >> l1) & 1,
                                                    (mask >> l2) & 1,
                                                )
                                            if req > cap_1[si]:
                                                return
                                        if wit[0] is None:
                                            wit[0] = (tuple(e_vec), tuple(c_vec), used_all)
                                        if not found_trem[0] and used_trem <= cap_trem:
                                            if all(
                                                x_to_trem_min(e_vec[pi], c_vec[pi]) <= (1 + e_vec[pi]) * t_rem
                                                for pi in range(6)
                                            ):
                                                found_trem[0] = True
                                        if not found_dinic[0]:
                                            if feasible_circulation_with_lbs(n4, a, b0_n1, t_rem, e_vec, c_vec):
                                                found_dinic[0] = True
                                        return
                                    p = PAIRS[idx]
                                    l1, l2 = OPP[p]
                                    rem_min = sum(lo_e[j] for j in range(idx + 1, 6))
                                    e_hi = rem_e - rem_min
                                    for e in range(lo_e[idx], e_hi + 1):
                                        c_hi = min(e, rem_c)
                                        c_lo = max(0, rem_c - (e_hi - e + rem_min))
                                        for cv in range(c_lo, c_hi + 1):
                                            r_all = req_priv_pair_uQ1(e, cv, a[l1], a[l2], n4, 1, 1)
                                            if used_all + r_all > rem_Wall:
                                                continue
                                            e_vec.append(e)
                                            c_vec.append(cv)
                                            bt(
                                                idx + 1,
                                                rem_e - e,
                                                rem_c - cv,
                                                used_all + r_all,
                                                used_trem + x_to_trem_min(e, cv),
                                                e_vec,
                                                c_vec,
                                            )
                                            e_vec.pop()
                                            c_vec.pop()
                                            if found_trem[0] and found_dinic[0]:
                                                return

                                bt(0, n2, c2, 0, 0, [], [])
                                if wit[0] is not None:
                                    ok_tup = True
                                    st_292 += 1
                                    if b0_n1 > 0:
                                        has_b0_pos = True
                                    slack_dist[rem_Wall - wit[0][2]] += 1
                                    c_split_dist[(c2, C_sz - c2)] += 1
                                    b0_c2_dist[(b0_n1, c2)] += 1
                                    t_rem_dist[t_rem] += 1
                                    n3_n4_dist[n3 + n4] += 1
                                    if found_trem[0]:
                                        ok_trem_tup = True
                                        st_trem += 1
                                    if found_dinic[0]:
                                        ok_dinic_tup = True
                                        st_dinic += 1
                        if ok_tup:
                            tup_292 += 1
                            if has_b0_pos:
                                b0_pos_tuples += 1
                            else:
                                b0_zero_only_tuples += 1
                        if ok_trem_tup:
                            tup_trem += 1
                        if ok_dinic_tup:
                            tup_dinic += 1

    assert (tup_292, st_292) == (292, 981)
    assert (tup_trem, st_trem) == (292, 981)
    assert (tup_dinic, st_dinic) == (292, 981)
    assert dict(slack_dist) == {0: 651, 1: 236, 2: 94}
    assert dict(c_split_dist) == {(0, 2): 305, (1, 1): 349, (2, 0): 327}
    assert (b0_zero_only_tuples, b0_pos_tuples) == (35, 257)
    assert min(n3_n4_dist) == 6 and max(n3_n4_dist) == 15
    assert min(t_rem_dist) == 5 and max(t_rem_dist) == 11

    print(f"[PASS] c_4=0, c_W=(0,0,0,0) baseline reproduced: {tup_292} tuples ({st_292} states)")
    print(f"[PASS] Simple-digraph X_p -> T_rem cap: {tup_trem}/{tup_292} tuples ({st_trem}/{st_292} states feasible)")
    print(f"[PASS] 30-node Dinic circulation w/ LBs: {tup_dinic}/{tup_292} tuples ({st_dinic}/{st_292} states feasible)")
    print(f"[PASS] W_all residual slack (rem_Wall - used_all): {sorted(slack_dist.items())}")
    print(f"[PASS] C-split (c_2, c_rem): {sorted(c_split_dist.items())}")
    print(f"[PASS] (b_0+n_1, c_2): {sorted(b0_c2_dist.items())}")
    print(f"[PASS] b_0+n_1=0-only tuples: {b0_zero_only_tuples}, b_0+n_1>=1 tuples: {b0_pos_tuples}")
    print(f"[PASS] |T_rem| dist: {sorted(t_rem_dist.items())}")
    print(f"[PASS] n_3+n_4 range: {min(n3_n4_dist)}..{max(n3_n4_dist)}")


def main():
    t0 = time.perf_counter()
    print("=" * 84)
    print("Woodall W-1976 Round 21 (G2-01, model: unknown)")
    print("Theorem 18 (Global C-Exclusion on W_all) + Adjacent-Capacity / Circulation Audit")
    print("=" * 84)

    verify_thm18_c_exclusion()
    verify_292_adjacent_and_integrality()

    dt = time.perf_counter() - t0
    print("=" * 84)
    print(f"ALL CHECKS PASSED (ZERO FLOATING-POINT, PURE STDLIB) in {dt:.3f}s")
    print("=" * 84)


if __name__ == "__main__":
    main()
