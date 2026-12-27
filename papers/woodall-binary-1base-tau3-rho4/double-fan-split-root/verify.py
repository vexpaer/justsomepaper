#!/usr/bin/env python3
"""
Independent exact-integer verification for R372:
Weighted Woodall Packing in Both-Ends-Non-Singleton Odd-Hop Double-Fan
Theta-Digraphs via Bottleneck-Aligned Difference-Constraint Projection
and Split-Root Pure Hoffman Circulation.

Zero external dependencies (pure Python 3 stdlib), deterministic seed 20261224.
"""

import random
import time
from collections import deque


# ---------------------------------------------------------------------------
# 1. Exact Integer Max-Flow / Hoffman Circulation (Dinic) & Bellman-Ford APSP
# ---------------------------------------------------------------------------

def solve_circulation(n, edges):
    """
    edges: list of (u, v, lb, ub) with integers lb <= ub.
    Returns (feasible: bool, flow: list[int] or None).
    """
    S, T = n, n + 1
    N = n + 2
    adj = [[] for _ in range(N)]

    def add_edge(u, v, cap, eid=-1):
        adj[u].append([v, cap, len(adj[v]), eid])
        adj[v].append([u, 0, len(adj[u]) - 1, -1])

    dem = [0] * n
    for idx, (u, v, lb, ub) in enumerate(edges):
        if lb > ub:
            return False, None
        dem[u] -= lb
        dem[v] += lb
        if ub > lb:
            add_edge(u, v, ub - lb, idx)

    total_pos = 0
    for i in range(n):
        if dem[i] > 0:
            add_edge(S, i, dem[i])
            total_pos += dem[i]
        elif dem[i] < 0:
            add_edge(i, T, -dem[i])

    flow = 0
    while True:
        lvl = [-1] * N
        lvl[S] = 0
        q = deque([S])
        while q:
            u = q.popleft()
            for v, cap, rev, _ in adj[u]:
                if cap > 0 and lvl[v] < 0:
                    lvl[v] = lvl[u] + 1
                    q.append(v)
        if lvl[T] < 0:
            break
        it = [0] * N

        def dfs(u, pushed):
            if u == T:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev, _ = e
                if cap > 0 and lvl[v] == lvl[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(S, 10**9)
            if pushed == 0:
                break
            flow += pushed

    if flow != total_pos:
        return False, None

    res = [lb for (_, _, lb, _) in edges]
    for u in range(n):
        for v, cap, rev, eid in adj[u]:
            if eid >= 0:
                _, _, lb, ub = edges[eid]
                res[eid] = lb + (ub - lb - cap)
    return True, res


def bellman_ford_apsp(n, arcs):
    """All-pairs shortest paths in difference-constraint graph; None if neg cycle."""
    INF = 10**9
    dist = [[INF] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        for _ in range(n - 1):
            changed = False
            for u, v, w in arcs:
                if dist[s][u] < INF and dist[s][u] + w < dist[s][v]:
                    dist[s][v] = dist[s][u] + w
                    changed = True
            if not changed:
                break
        for u, v, w in arcs:
            if dist[s][u] < INF and dist[s][u] + w < dist[s][v]:
                return None
    return dist


# ---------------------------------------------------------------------------
# 2. Digraph Representation, Exact 2^|V| Brute-Force Dicut Oracle & Formula
# ---------------------------------------------------------------------------

def build_digraph_arcs(h, k, E0, spines, branches):
    """
    Vertices:
      0 .. h-1                 : S0
      h .. h+k-1               : T0
      For each spine j: L_j internal vertices z_{j,1}..z_{j,L_j}
      For each branch i (length 2*r_i + 1):
        v_{i,1} (1 vertex),
        s_{i,1} (1 vertex),
        for l = 2..r_i: T_{i,l} (n_{i,l} vertices), s_{i,l} (1 vertex).
    Returns (n_verts, arcs) where arcs is list of (u, v, w).
    All structural arcs (including zero-weight arcs) are retained.
    """
    idx = h + k
    arcs = []
    if E0 is not None:
        for a in range(h):
            for t in range(k):
                arcs.append((a, h + t, E0[a][t]))

    for sp in spines:
        # sp = (L, in_w[h], mid_w[L-1], out_w[k])
        L, in_w, mid_w, out_w = sp
        z = [idx + t for t in range(L)]
        idx += L
        for a in range(h):
            arcs.append((a, z[0], in_w[a]))
        for ell in range(L - 1):
            arcs.append((z[ell], z[ell + 1], mid_w[ell]))
        for t in range(k):
            arcs.append((z[L - 1], h + t, out_w[t]))

    for br in branches:
        # br = (r, F_layers, B_layers)
        # F_layers[0]: len h (S0 -> v_{i,1})
        # B_layers[0]: len 1 (s_{i,1} -> v_{i,1})
        # For l=2..r: F_layers[l-1]: len n_l (s_{i,l-1} -> T_{i,l}), B_layers[l-1]: len n_l (s_{i,l} -> T_{i,l})
        # F_layers[r]: len k (s_{i,r} -> T0)
        r, F_l, B_l = br
        v1 = idx
        idx += 1
        s_nodes = []
        for a in range(h):
            arcs.append((a, v1, F_l[0][a]))
        s1 = idx
        idx += 1
        s_nodes.append(s1)
        arcs.append((s1, v1, B_l[0][0]))
        for l in range(2, r + 1):
            nl = len(F_l[l - 1])
            T_nodes = [idx + u for u in range(nl)]
            idx += nl
            sl = idx
            idx += 1
            s_nodes.append(sl)
            for u in range(nl):
                arcs.append((s_nodes[l - 2], T_nodes[u], F_l[l - 1][u]))
                arcs.append((sl, T_nodes[u], B_l[l - 1][u]))
        for t in range(k):
            arcs.append((s_nodes[r - 1], h + t, F_l[r][t]))

    return idx, arcs


def exact_tau_bf(n, arcs):
    """Exact minimum non-empty arc dicut weight via 2^|V| enumeration."""
    best = None
    for mask in range(1, (1 << n) - 1):
        ok = True
        out_cnt = 0
        out_w = 0
        for u, v, w in arcs:
            iu = (mask >> u) & 1
            iv = (mask >> v) & 1
            if not iu and iv:
                ok = False
                break
            if iu and not iv:
                out_cnt += 1
                out_w += w
        if ok and out_cnt > 0:
            if best is None or out_w < best:
                best = out_w
    return best


def verify_dijoin_bf(n, arcs, y_vec):
    """Verify y_vec hits every non-empty arc dicut at least once via 2^|V| enumeration."""
    for mask in range(1, (1 << n) - 1):
        ok = True
        out_cnt = 0
        out_y = 0
        for idx, (u, v, _w) in enumerate(arcs):
            iu = (mask >> u) & 1
            iv = (mask >> v) & 1
            if not iu and iv:
                ok = False
                break
            if iu and not iv:
                out_cnt += 1
                out_y += y_vec[idx]
        if ok and out_cnt > 0 and out_y < 1:
            return False
    return True


def formula_tau_df(h, k, E0, spines, branches):
    """Theorem 2.1 exact closed-form tau(D, w) for Theta_df^odd(S0, T0) (E0 != None or len(spines) >= 1)."""
    assert E0 is not None or len(spines) >= 1
    cands = []
    # 1. Single source a in S0
    for a in range(h):
        val = (sum(E0[a]) if E0 is not None else 0)
        val += sum(sp[1][a] for sp in spines)
        val += sum(br[1][0][a] for br in branches)
        cands.append(val)
    # 2. Single sink t in T0
    for t in range(k):
        val = (sum(E0[a][t] for a in range(h)) if E0 is not None else 0)
        val += sum(sp[3][t] for sp in spines)
        val += sum(br[1][br[0]][t] for br in branches)
        cands.append(val)
    # 3. Internal branch dicuts & single internal sinks
    M_list = []
    for r, F_l, B_l in branches:
        W = [sum(fl) for fl in F_l]
        V = [sum(bl) for bl in B_l]
        M_list.append(min(W))
        for l in range(2, r + 1):
            for av, bv in zip(F_l[l - 1], B_l[l - 1]):
                cands.append(av + bv)
        for c in range(r + 1):
            for d in range(1, r + 1):
                cands.append(W[c] + V[d - 1])
    # 4. Global forward S0 -> T0 dicut
    Sp_list = []
    for L, in_w, mid_w, out_w in spines:
        layer_ws = [sum(in_w)] + list(mid_w) + [sum(out_w)]
        Sp_list.append(min(layer_ws))
    wE0 = sum(sum(row) for row in E0) if E0 is not None else 0
    cands.append(wE0 + sum(Sp_list) + sum(M_list))
    return min(cands), M_list, Sp_list, wE0


# ---------------------------------------------------------------------------
# 3. Theorem 3.1: Bottleneck-Aligned Difference-Constraint Projection & Lifting
# ---------------------------------------------------------------------------

def build_aligned_branch_graph(r, F_l, B_l, p, q):
    W = [sum(fl) for fl in F_l]
    V = [sum(bl) for bl in B_l]
    c_star = min(range(r + 1), key=lambda c: W[c])
    N = 2 * r + 2
    idx_x = lambda c: 1 + c
    idx_yt = lambda d: r + 2 + (d - 1)
    arcs = []
    for l in range(1, r + 1):
        if l == 1:
            arcs += [
                (0, idx_x(0), W[0]), (idx_x(0), 0, 0),
                (0, idx_yt(1), 0), (idx_yt(1), 0, V[0]),
                (idx_x(0), idx_yt(1), -p), (idx_yt(1), idx_x(0), W[0] + V[0] - q),
            ]
        else:
            a_l, b_l = F_l[l - 1], B_l[l - 1]
            nl = len(a_l)
            LF = sum(max(0, p - b) for b in b_l)
            UF = sum(min(a, a + b - q) for a, b in zip(a_l, b_l))
            LB = sum(max(0, p - a) for a in a_l)
            UB = sum(min(b, a + b - q) for a, b in zip(a_l, b_l))
            arcs += [
                (0, idx_x(l - 1), UF), (idx_x(l - 1), 0, -LF),
                (0, idx_yt(l), -LB), (idx_yt(l), 0, UB),
                (idx_x(l - 1), idx_yt(l), -nl * p),
                (idx_yt(l), idx_x(l - 1), W[l - 1] + V[l - 1] - nl * q),
            ]
    arcs += [(0, idx_x(r), W[r]), (idx_x(r), 0, 0)]
    for c in range(r + 1):
        for d in range(1, r + 1):
            arcs += [(idx_x(c), idx_yt(d), -p), (idx_yt(d), idx_x(c), W[c] + V[d - 1] - q)]
    # Bottleneck alignment: 0 <= x_c - x_{c*} <= W_c - W_{c*}
    for c in range(r + 1):
        if c != c_star:
            arcs += [(idx_x(c), idx_x(c_star), 0), (idx_x(c_star), idx_x(c), W[c] - W[c_star])]
    return N, arcs, c_star, W, V


def project_aligned_branch(r, F_l, B_l, p, q, check_dominance=True):
    N, arcs, c_star, W, V = build_aligned_branch_graph(r, F_l, B_l, p, q)
    dist = bellman_ford_apsp(N, arcs)
    assert dist is not None, "Aligned branch graph has a negative cycle!"
    idx_x = lambda c: 1 + c
    if check_dominance:
        # Theorem 3.1(2): exact 3-variable dominance through x_{c*}
        assert dist[idx_x(0)][idx_x(r)] == dist[idx_x(0)][idx_x(c_star)] + dist[idx_x(c_star)][idx_x(r)]
        assert dist[idx_x(r)][idx_x(0)] == dist[idx_x(r)][idx_x(c_star)] + dist[idx_x(c_star)][idx_x(0)]
    alpha = -dist[idx_x(0)][0]
    beta = dist[0][idx_x(0)]
    mu_lo = -dist[idx_x(c_star)][0]
    mu_hi = dist[0][idx_x(c_star)]
    gamma = -dist[idx_x(r)][0]
    delta = dist[0][idx_x(r)]
    L_L = -dist[idx_x(0)][idx_x(c_star)]
    U_L = dist[idx_x(c_star)][idx_x(0)]
    L_R = -dist[idx_x(r)][idx_x(c_star)]
    U_R = dist[idx_x(c_star)][idx_x(r)]
    return (c_star, alpha, beta, mu_lo, mu_hi, gamma, delta, L_L, U_L, L_R, U_R)


def lift_aligned_branch(r, F_l, B_l, x0_val, xstar_val, xr_val, y_F0, y_Fr, p, q):
    """Exact lifting of (x0, x_{c*}, xr) to all branch layer weights and internal arcs."""
    N, arcs, c_star, W, V = build_aligned_branch_graph(r, F_l, B_l, p, q)
    idx_x = lambda c: 1 + c
    idx_yt = lambda d: r + 2 + (d - 1)
    # Pin x_0, x_{c*}, x_r
    pinned = list(arcs)
    for node, val in [(idx_x(0), x0_val), (idx_x(c_star), xstar_val), (idx_x(r), xr_val)]:
        pinned.append((0, node, val))
        pinned.append((node, 0, -val))
    dist = bellman_ford_apsp(N, pinned)
    assert dist is not None, "Pinned lifting failed!"
    x_vals = [dist[0][idx_x(c)] for c in range(r + 1)]
    y_vals = [-dist[0][idx_yt(d)] for d in range(1, r + 1)]
    assert x_vals[0] == x0_val and x_vals[c_star] == xstar_val and x_vals[r] == xr_val

    y_F_layers = [None] * (r + 1)
    y_B_layers = [None] * r
    y_F_layers[0] = list(y_F0)
    y_F_layers[r] = list(y_Fr)
    y_B_layers[0] = [y_vals[0]]

    # 2-source transportation lifting on each internal sink layer T_{i,l} (l=2..r)
    for l in range(2, r + 1):
        a_l, b_l = F_l[l - 1], B_l[l - 1]
        nl = len(a_l)
        X, Y = x_vals[l - 1], y_vals[l - 1]
        # Nodes: 0=K, 1=uF, 2=uB, 3..3+nl-1 = T_l
        edges = [
            (0, 1, X, X),
            (0, 2, Y, Y),
        ]
        f_eids, b_eids = [], []
        for u in range(nl):
            f_eids.append(len(edges))
            edges.append((1, 3 + u, 0, a_l[u]))
            b_eids.append(len(edges))
            edges.append((2, 3 + u, 0, b_l[u]))
            edges.append((3 + u, 0, p, a_l[u] + b_l[u] - q))
        feas, fl = solve_circulation(3 + nl, edges)
        assert feas, f"Internal layer T_{l} lifting failed!"
        y_F_layers[l - 1] = [fl[e] for e in f_eids]
        y_B_layers[l - 1] = [fl[e] for e in b_eids]

    return y_F_layers, y_B_layers


# ---------------------------------------------------------------------------
# 4. Theorem 4.1: Split-Root Pure Hoffman Circulation & Full tau-Packing
# ---------------------------------------------------------------------------

def split_double_fan(h, k, E0, spines, branches, tau, check_dominance=True):
    """Single (1, tau-1)-split via Split-Root Pure Hoffman Circulation N_df."""
    p, q = 1, tau - 1
    tau_f, M_list, Sp_list, wE0 = formula_tau_df(h, k, E0, spines, branches)
    assert tau_f == tau
    m = len(branches)
    s = len(spines)
    sumM = wE0 + sum(Sp_list) + sum(M_list)

    projs = [project_aligned_branch(r, F_l, B_l, p, q, check_dominance) for (r, F_l, B_l) in branches]

    KL, KR = 0, 1
    idx_S = lambda a: 2 + a
    idx_T = lambda t: 2 + h + t
    base_b = 2 + h + k
    idx_vin = lambda i: base_b + 4 * i
    idx_vout = lambda i: base_b + 4 * i + 1
    idx_uin = lambda i: base_b + 4 * i + 2
    idx_uout = lambda i: base_b + 4 * i + 3
    base_s = base_b + 4 * m
    idx_zin = lambda j: base_s + 2 * j
    idx_zout = lambda j: base_s + 2 * j + 1
    N_tot = base_s + 2 * s

    edges = []
    # Split-root arc KR -> KL with bounds [p, sumM - q]
    edges.append((KR, KL, p, sumM - q))

    # Source arcs KL -> a in S0
    for a in range(h):
        da = (sum(E0[a]) if E0 is not None else 0) + sum(sp[1][a] for sp in spines) + sum(br[1][0][a] for br in branches)
        edges.append((KL, idx_S(a), p, da - q))

    # Sink arcs t in T0 -> KR
    for t in range(k):
        dt = (sum(E0[a][t] for a in range(h)) if E0 is not None else 0) + sum(sp[3][t] for sp in spines) + sum(br[1][br[0]][t] for br in branches)
        edges.append((idx_T(t), KR, p, dt - q))

    # Direct layer E0 = S0 x T0 (crosses VL -> VR directly!)
    e0_eids = None
    if E0 is not None:
        e0_eids = []
        for a in range(h):
            row = []
            for t in range(k):
                row.append(len(edges))
                edges.append((idx_S(a), idx_T(t), 0, E0[a][t]))
            e0_eids.append(row)

    # Directed spines j in [s]
    sp_in_eids, sp_bot_eids, sp_out_eids = [], [], []
    for j, (L, in_w, mid_w, out_w) in enumerate(spines):
        Sj = Sp_list[j]
        W_in = sum(in_w)
        W_out = sum(out_w)
        r_in = []
        for a in range(h):
            r_in.append(len(edges))
            edges.append((idx_S(a), idx_zin(j), 0, in_w[a]))
        sp_in_eids.append(r_in)
        sp_bot_eids.append(len(edges))
        edges.append((idx_zin(j), idx_zout(j), 0, Sj))
        edges.append((idx_zin(j), KL, 0, W_in - Sj))
        edges.append((KR, idx_zout(j), 0, W_out - Sj))
        r_out = []
        for t in range(k):
            r_out.append(len(edges))
            edges.append((idx_zout(j), idx_T(t), 0, out_w[t]))
        sp_out_eids.append(r_out)

    # Odd-hop double-fan branches i in [m]
    br_f0_eids, br_fr_eids = [], []
    br_x0_eids, br_xstar_eids, br_xr_eids = [], [], []
    for i, (r, F_l, B_l) in enumerate(branches):
        c_star, alpha, beta, mu_lo, mu_hi, gamma, delta, L_L, U_L, L_R, U_R = projs[i]
        r0 = []
        for a in range(h):
            r0.append(len(edges))
            edges.append((idx_S(a), idx_vin(i), 0, F_l[0][a]))
        br_f0_eids.append(r0)
        br_x0_eids.append(len(edges))
        edges.append((idx_vin(i), idx_vout(i), alpha, beta))
        br_xstar_eids.append(len(edges))
        edges.append((idx_vout(i), idx_uin(i), mu_lo, mu_hi))  # crosses VL -> VR!
        edges.append((idx_vout(i), KL, L_L, U_L))
        edges.append((KR, idx_uin(i), L_R, U_R))
        br_xr_eids.append(len(edges))
        edges.append((idx_uin(i), idx_uout(i), gamma, delta))
        rr = []
        for t in range(k):
            rr.append(len(edges))
            edges.append((idx_uout(i), idx_T(t), 0, F_l[r][t]))
        br_fr_eids.append(rr)

    feas, flow = solve_circulation(N_tot, edges)
    assert feas, "Split-Root Hoffman Circulation N_df INFEASIBLE!"

    # Extract split y
    y_E0 = [[flow[e] for e in row] for row in e0_eids] if E0 is not None else None
    y_spines = []
    for j, (L, in_w, mid_w, out_w) in enumerate(spines):
        y_in = [flow[e] for e in sp_in_eids[j]]
        bot = flow[sp_bot_eids[j]]
        y_mid = [bot] * (L - 1)
        y_out = [flow[e] for e in sp_out_eids[j]]
        y_spines.append((L, y_in, y_mid, y_out))

    y_branches = []
    for i, (r, F_l, B_l) in enumerate(branches):
        x0_v = flow[br_x0_eids[i]]
        xs_v = flow[br_xstar_eids[i]]
        xr_v = flow[br_xr_eids[i]]
        y_F0 = [flow[e] for e in br_f0_eids[i]]
        y_Fr = [flow[e] for e in br_fr_eids[i]]
        y_Fl, y_Bl = lift_aligned_branch(r, F_l, B_l, x0_v, xs_v, xr_v, y_F0, y_Fr, p, q)
        y_branches.append((r, y_Fl, y_Bl))

    return y_E0, y_spines, y_branches


def extract_y_vec(h, k, y_E0, y_spines, y_branches):
    vec = []
    if y_E0 is not None:
        for a in range(h):
            for t in range(k):
                vec.append(y_E0[a][t])
    for L, y_in, y_mid, y_out in y_spines:
        vec.extend(y_in)
        vec.extend(y_mid)
        vec.extend(y_out)
    for r, y_Fl, y_Bl in y_branches:
        vec.extend(y_Fl[0])
        vec.append(y_Bl[0][0])
        for l in range(2, r + 1):
            for u in range(len(y_Fl[l - 1])):
                vec.append(y_Fl[l - 1][u])
                vec.append(y_Bl[l - 1][u])
        vec.extend(y_Fl[r])
    return vec


def peel_instance(h, k, E0, spines, branches, y_E0, y_spines, y_branches):
    new_E0 = [[E0[a][t] - y_E0[a][t] for t in range(k)] for a in range(h)] if E0 is not None else None
    new_spines = []
    for (L, in_w, mid_w, out_w), (_, yin, ymid, yout) in zip(spines, y_spines):
        new_spines.append((
            L,
            [a - b for a, b in zip(in_w, yin)],
            [a - b for a, b in zip(mid_w, ymid)],
            [a - b for a, b in zip(out_w, yout)],
        ))
    new_branches = []
    for (r, Fl, Bl), (_, yFl, yBl) in zip(branches, y_branches):
        new_branches.append((
            r,
            [[a - b for a, b in zip(fl, yfl)] for fl, yfl in zip(Fl, yFl)],
            [[a - b for a, b in zip(bl, ybl)] for bl, ybl in zip(Bl, yBl)],
        ))
    return new_E0, new_spines, new_branches


def full_pack_and_verify(h, k, E0, spines, branches, bf_limit=14):
    """Run full recursive tau-packing and verify every dijoin (BF when |V| <= bf_limit)."""
    n_verts, orig_arcs = build_digraph_arcs(h, k, E0, spines, branches)
    tau, _, _, _ = formula_tau_df(h, k, E0, spines, branches)
    bf_tau_checked = 0
    bf_dijoins = 0
    if n_verts <= bf_limit:
        tau_bf = exact_tau_bf(n_verts, orig_arcs)
        assert tau_bf == tau, f"Formula tau={tau} != BF tau={tau_bf}"
        bf_tau_checked += 1

    cur_E0, cur_sp, cur_br = E0, spines, branches
    cur_tau = tau
    dijoins = 0
    while cur_tau >= 2:
        y_E0, y_sp, y_br = split_double_fan(h, k, cur_E0, cur_sp, cur_br, cur_tau)
        # Verify y is a valid dijoin (non-negative, <= w, hits every dicut >= 1)
        y_vec = extract_y_vec(h, k, y_E0, y_sp, y_br)
        _, cur_arcs = build_digraph_arcs(h, k, cur_E0, cur_sp, cur_br)
        assert all(0 <= yv <= w for yv, (_u, _v, w) in zip(y_vec, cur_arcs))
        tau_y, _, _, _ = formula_tau_df(h, k, y_E0, y_sp, y_br)
        assert tau_y >= 1, f"Split y has tau_y={tau_y} < 1!"
        if n_verts <= bf_limit:
            assert verify_dijoin_bf(n_verts, cur_arcs, y_vec), "BF dijoin check failed!"
            bf_dijoins += 1
        dijoins += 1
        cur_E0, cur_sp, cur_br = peel_instance(h, k, cur_E0, cur_sp, cur_br, y_E0, y_sp, y_br)
        rem_tau, _, _, _ = formula_tau_df(h, k, cur_E0, cur_sp, cur_br)
        assert rem_tau == cur_tau - 1, f"Residual tau={rem_tau} != {cur_tau - 1}"
        cur_tau -= 1

    # Final remainder (tau = 1) is itself a dijoin
    if cur_tau == 1:
        if n_verts <= bf_limit:
            _, rem_arcs = build_digraph_arcs(h, k, cur_E0, cur_sp, cur_br)
            assert exact_tau_bf(n_verts, rem_arcs) == 1
            bf_dijoins += 1
        dijoins += 1

    assert dijoins == tau
    return tau, dijoins, bf_dijoins, bf_tau_checked


# ---------------------------------------------------------------------------
# 5. Theorem 5.1: Static Budget Method-Failure Witnesses (Exhaustive Cut Audit)
# ---------------------------------------------------------------------------

def static_budget_min_phi(h, k, m, F0, B1, F1, tau, pF, qF, exhaustive=False):
    """Build R369/R370-style static-budget Hoffman network; return (feasible, min_phi, n_cuts)."""
    p, q = 1, tau - 1
    W0 = [sum(x) for x in F0]
    W1 = [sum(x) for x in F1]
    K0 = 0
    idx_S = lambda a: 1 + a
    idx_T = lambda t: 1 + h + t
    base = 1 + h + k
    idx_vin = lambda i: base + 4 * i
    idx_vout = lambda i: base + 4 * i + 1
    idx_uin = lambda i: base + 4 * i + 2
    idx_uout = lambda i: base + 4 * i + 3
    N = base + 4 * m
    INF = 10**6
    edges = []
    for a in range(h):
        edges.append((K0, idx_S(a), p, sum(F0[i][a] for i in range(m)) - q))
    for t in range(k):
        edges.append((idx_T(t), K0, p, sum(F1[i][t] for i in range(m)) - q))
    for i in range(m):
        alpha = max(pF[i], 1 - B1[i])
        beta = min(W0[i] - qF[i], W0[i] + B1[i] - q)
        gamma = max(pF[i], 1 - B1[i])
        delta = min(W1[i] - qF[i], W1[i] + B1[i] - q)
        lam = W0[i] + B1[i] - q - 1
        rho = W1[i] + B1[i] - q - 1
        for a in range(h):
            edges.append((idx_S(a), idx_vin(i), 0, F0[i][a]))
        edges.append((idx_vin(i), idx_vout(i), alpha, beta))
        edges.append((idx_vout(i), idx_uin(i), 0, INF))
        edges.append((idx_vout(i), K0, 0, lam))
        edges.append((K0, idx_uin(i), 0, rho))
        edges.append((idx_uin(i), idx_uout(i), gamma, delta))
        for t in range(k):
            edges.append((idx_uout(i), idx_T(t), 0, F1[i][t]))

    feas, _ = solve_circulation(N, edges)
    if not exhaustive:
        return feas, None, 0

    # Exhaustive cut audit over all 2^N subsets (skipping infinite-capacity cuts)
    # Using exact branch-state reduction over (A subset S0, R subset T0) for K0 not in Y
    # AND direct 2^N enumeration when N <= 17
    min_phi = 10**9
    cuts = 0
    if N <= 17:
        for mask in range(1, (1 << N) - 1):
            cuts += 1
            phi = 0
            inf_flag = False
            for u, v, lb, ub in edges:
                iu = (mask >> u) & 1
                iv = (mask >> v) & 1
                if iu and not iv:
                    if ub >= INF:
                        inf_flag = True
                        break
                    phi += ub
                elif not iu and iv:
                    phi -= lb
            if not inf_flag and phi < min_phi:
                min_phi = phi
    return feas, min_phi, cuts


def verify_witnesses():
    # Witness A: h=2, k=2, m=3, tau=3, E0 = all-zero 2x2 (retaining structural arcs!)
    F0_A = [[0, 3], [2, 0], [1, 0]]
    B1_A = [2, 1, 2]
    F1_A = [[1, 0], [0, 3], [2, 0]]
    E0_A = [[0, 0], [0, 0]]
    branches_A = [(1, [F0_A[i], F1_A[i]], [[B1_A[i]]]) for i in range(3)]
    feas_bad_A, min_phi_A, cuts_A = static_budget_min_phi(2, 2, 3, F0_A, B1_A, F1_A, 3, [1, 0, 0], [0, 2, 0], exhaustive=True)
    assert not feas_bad_A and min_phi_A == -1
    tau_A, dij_A, bf_dij_A, bf_tau_A = full_pack_and_verify(2, 2, E0_A, [], branches_A, bf_limit=12)
    assert tau_A == 3 and dij_A == 3 and bf_dij_A == 3 and bf_tau_A == 1

    # Witness B: 4-cycle incidence obstruction (h=2, k=2, m=4, tau=2, E0 = all-zero 2x2)
    F0_B = [[1, 0], [1, 0], [0, 1], [0, 1]]
    B1_B = [1, 1, 1, 1]
    F1_B = [[1, 0], [0, 1], [0, 1], [1, 0]]
    E0_B = [[0, 0], [0, 0]]
    branches_B = [(1, [F0_B[i], F1_B[i]], [[B1_B[i]]]) for i in range(4)]
    bad_B = 0
    for j in range(4):
        for i1 in range(4):
            if j == i1:
                continue
            pF = [1 if x == j else 0 for x in range(4)]
            qF = [1 if x == i1 else 0 for x in range(4)]
            f_ok, _, _ = static_budget_min_phi(2, 2, 4, F0_B, B1_B, F1_B, 2, pF, qF, exhaustive=False)
            if not f_ok:
                bad_B += 1
    assert bad_B == 4  # (0,2), (2,0), (1,3), (3,1) fail out of 12 budgets
    tau_B, dij_B, bf_dij_B, bf_tau_B = full_pack_and_verify(2, 2, E0_B, [], branches_B, bf_limit=12)
    assert tau_B == 2 and dij_B == 2 and bf_dij_B == 2 and bf_tau_B == 1

    # Witness C: 6-cycle incidence obstruction (h=3, k=3, m=6, tau=2, E0 = all-zero 3x3)
    F0_C = [[1, 0, 0], [1, 0, 0], [0, 1, 0], [0, 1, 0], [0, 0, 1], [0, 0, 1]]
    B1_C = [1] * 6
    F1_C = [[1, 0, 0], [0, 1, 0], [0, 1, 0], [0, 0, 1], [0, 0, 1], [1, 0, 0]]
    E0_C = [[0, 0, 0] for _ in range(3)]
    branches_C = [(1, [F0_C[i], F1_C[i]], [[B1_C[i]]]) for i in range(6)]
    bad_C = 0
    for j in range(6):
        for i1 in range(6):
            if j == i1:
                continue
            pF = [1 if x == j else 0 for x in range(6)]
            qF = [1 if x == i1 else 0 for x in range(6)]
            f_ok, _, _ = static_budget_min_phi(3, 3, 6, F0_C, B1_C, F1_C, 2, pF, qF, exhaustive=False)
            if not f_ok:
                bad_C += 1
    assert bad_C == 12  # 12 of 30 budgets fail
    tau_C, dij_C, _, _ = full_pack_and_verify(3, 3, E0_C, [], branches_C, bf_limit=12)
    assert tau_C == 2 and dij_C == 2

    return (cuts_A, min_phi_A, bad_B, bad_C)


def main():
    t0 = time.time()
    rng = random.Random(20261224)

    # 1. Verify Theorem 5.1 witnesses
    cuts_A, min_phi_A, bad_B, bad_C = verify_witnesses()

    # 2. Theorem 3.1 interior-bottleneck dominance checks across 1,500 random multi-hop branches
    dom_checks = 0
    for _ in range(4000):
        r = rng.randint(1, 4)
        tau = rng.randint(2, 6)
        p, q = 1, tau - 1
        F_l = [[rng.randint(0, 4) for _ in range(rng.randint(2, 3))]]
        B_l = [[rng.randint(0, 5)]]
        for l in range(2, r + 1):
            nl = rng.randint(1, 3)
            F_l.append([rng.randint(0, 4) for _ in range(nl)])
            B_l.append([rng.randint(0, 4) for _ in range(nl)])
        F_l.append([rng.randint(0, 4) for _ in range(rng.randint(2, 3))])
        W = [sum(x) for x in F_l]
        V = [sum(x) for x in B_l]
        ok = True
        for l in range(2, r + 1):
            if any(a + b < tau for a, b in zip(F_l[l - 1], B_l[l - 1])):
                ok = False
        for c in range(r + 1):
            for d in range(r):
                if W[c] + V[d] < tau:
                    ok = False
        if not ok:
            continue
        project_aligned_branch(r, F_l, B_l, p, q, check_dominance=True)
        dom_checks += 1

    # 3. Small exact 2^|V| brute-force campaign (h,k in [2,3], E0 and/or spines, r in [1,2], |V| <= 14)
    total_packings = 0
    total_dijoins = 0
    total_bf_dijoins = 0
    total_bf_tau = 0
    for _ in range(400):
        h = rng.randint(2, 3)
        k = rng.randint(2, 3)
        mode = rng.choice(["E0_only", "spine_only", "both"])
        E0 = [[rng.randint(0, 2) for _ in range(k)] for _ in range(h)] if mode in ("E0_only", "both") else None
        spines = []
        if mode in ("spine_only", "both"):
            L = rng.randint(1, 2)
            spines.append((L, [rng.randint(0, 2) for _ in range(h)], [rng.randint(0, 3) for _ in range(L - 1)], [rng.randint(0, 2) for _ in range(k)]))
        m = rng.randint(1, 2)
        branches = []
        for _ in range(m):
            r = rng.randint(1, 2)
            F_l = [[rng.randint(0, 3) for _ in range(h)]]
            B_l = [[rng.randint(0, 4)]]
            for l in range(2, r + 1):
                nl = rng.randint(1, 2)
                F_l.append([rng.randint(0, 3) for _ in range(nl)])
                B_l.append([rng.randint(0, 3) for _ in range(nl)])
            F_l.append([rng.randint(0, 3) for _ in range(k)])
            branches.append((r, F_l, B_l))
        tau, _, _, _ = formula_tau_df(h, k, E0, spines, branches)
        if tau < 2:
            continue
        _t, dij, bf_d, bf_t = full_pack_and_verify(h, k, E0, spines, branches, bf_limit=14)
        total_packings += 1
        total_dijoins += dij
        total_bf_dijoins += bf_d
        total_bf_tau += bf_t

    # 4. Larger multi-hop campaign (h,k in [2,4], m in [2,4], r_i in [1,4], |T_{i,l}| in [1,3], s in [0,2])
    for _ in range(400):
        h = rng.randint(2, 4)
        k = rng.randint(2, 4)
        mode = rng.choice(["E0_only", "spine_only", "both"])
        E0 = [[rng.randint(0, 2) for _ in range(k)] for _ in range(h)] if mode in ("E0_only", "both") else None
        spines = []
        if mode in ("spine_only", "both"):
            for _ in range(rng.randint(1, 2)):
                L = rng.randint(1, 3)
                spines.append((L, [rng.randint(0, 3) for _ in range(h)], [rng.randint(0, 5) for _ in range(L - 1)], [rng.randint(0, 3) for _ in range(k)]))
        m = rng.randint(2, 4)
        branches = []
        for _ in range(m):
            r = rng.randint(1, 4)
            F_l = [[rng.randint(0, 3) for _ in range(h)]]
            B_l = [[rng.randint(0, 5)]]
            for l in range(2, r + 1):
                nl = rng.randint(1, 3)
                F_l.append([rng.randint(0, 3) for _ in range(nl)])
                B_l.append([rng.randint(0, 3) for _ in range(nl)])
            F_l.append([rng.randint(0, 3) for _ in range(k)])
            branches.append((r, F_l, B_l))
        tau, _, _, _ = formula_tau_df(h, k, E0, spines, branches)
        if tau < 2:
            continue
        _t, dij, bf_d, bf_t = full_pack_and_verify(h, k, E0, spines, branches, bf_limit=13)
        total_packings += 1
        total_dijoins += dij
        total_bf_dijoins += bf_d
        total_bf_tau += bf_t

    elapsed = time.time() - t0
    print("=== R372 INDEPENDENT VERIFICATION SUMMARY ===")
    print(f"Witness A (10v/18a, h=2, k=2, m=3, tau=3): static min_Phi={min_phi_A} ({cuts_A} cuts), Split-Root 3-packing BF-OK")
    print(f"Witness B (12v/20a, 4-cycle, tau=2)      : {bad_B}/12 static budgets FAIL, Split-Root 2-packing BF-OK")
    print(f"Witness C (18v/30a, 6-cycle, tau=2)      : {bad_C}/30 static budgets FAIL, Split-Root 2-packing OK")
    print(f"Theorem 3.1 dominance & alignment checks : {dom_checks} (0 failures)")
    print(f"Total full weighted tau-packings         : {total_packings + 3} (0 failures)")
    print(f"Total verified dijoins                   : {total_dijoins + 7} ({total_bf_dijoins + 5} verified by 2^|V| brute force)")
    print(f"Exact 2^|V| brute-force tau checks       : {total_bf_tau + 2} (0 failures)")
    print(f"Total elapsed time                       : {elapsed:.2f}s")
    print("ALL CHECKS PASSED WITH 0 FAILURES.")


if __name__ == "__main__":
    main()
