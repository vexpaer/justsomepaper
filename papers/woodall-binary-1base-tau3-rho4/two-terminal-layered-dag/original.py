#!/usr/bin/env python3
"""
Independent pure-Python verifier for R380:
Weighted Woodall Packing in Arbitrary Two-Terminal Non-Singleton Layered Hybrid
Theta-DAGs Theta_DAG(H) via Max-Flow-Factored Dual-Hub Pure Hoffman Circulation.

Standard library only. Deterministic seed: 20261224.
Formalization status: Unformalized in Lean 4.
"""

import random
import time
from collections import deque

INF = 10**15


class Dinic:
    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        idx = len(self.adj[u])
        self.adj[u].append([v, cap, len(self.adj[v])])
        self.adj[v].append([u, 0, idx])
        return (u, idx, cap)

    def bfs(self, s, t, level):
        for i in range(self.n):
            level[i] = -1
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in self.adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        return level[t] >= 0

    def dfs(self, u, t, f, level, it):
        if u == t:
            return f
        while it[u] < len(self.adj[u]):
            v, cap, rev = self.adj[u][it[u]]
            if cap > 0 and level[v] == level[u] + 1:
                d = self.dfs(v, t, min(f, cap), level, it)
                if d > 0:
                    self.adj[u][it[u]][1] -= d
                    self.adj[v][rev][1] += d
                    return d
            it[u] += 1
        return 0

    def max_flow(self, s, t):
        flow = 0
        level = [-1] * self.n
        while self.bfs(s, t, level):
            it = [0] * self.n
            while True:
                f = self.dfs(s, t, INF, level, it)
                if f == 0:
                    break
                flow += f
        return flow


def bf_tau(n, arcs):
    """Exact 2^|V| brute-force minimum dicut weight."""
    in_mask = [0] * n
    for u, v, w in arcs:
        in_mask[v] |= (1 << u)
    best = INF
    for mask in range(1, (1 << n) - 1):
        ok = True
        for v in range(n):
            if (mask >> v) & 1:
                if (in_mask[v] & ~mask) != 0:
                    ok = False
                    break
        if ok:
            cut = sum(w for u, v, w in arcs if ((mask >> u) & 1) and not ((mask >> v) & 1))
            if cut < best:
                best = cut
    return best


# ---------------------------------------------------------------------------
# Type M Star Projection (APSP + Multi-Layer Alternating Cuts) + 2-Source Transport
# ---------------------------------------------------------------------------

def two_source_transport(caps_a, caps_b, lo_v, hi_v, total_a, total_b):
    k = len(caps_a)
    srcA, srcB = 0, 1
    snk = 2 + k
    SS, TT = snk + 1, snk + 2
    g = Dinic(TT + 1)
    bal = [0] * (TT + 1)

    def add_lb(u, v, lo, hi):
        assert lo <= hi, f"Transport bad bounds [{lo}, {hi}]"
        bal[v] += lo
        bal[u] -= lo
        return (lo, g.add_edge(u, v, hi - lo))

    hA, hB = [], []
    for i in range(k):
        hA.append(add_lb(srcA, 2 + i, 0, caps_a[i]))
        hB.append(add_lb(srcB, 2 + i, 0, caps_b[i]))
        add_lb(2 + i, snk, lo_v[i], hi_v[i])
    add_lb(snk, srcA, total_a, total_a)
    add_lb(snk, srcB, total_b, total_b)

    need = 0
    for u in range(SS):
        if bal[u] > 0:
            g.add_edge(SS, u, bal[u])
            need += bal[u]
        elif bal[u] < 0:
            g.add_edge(u, TT, -bal[u])

    fl = g.max_flow(SS, TT)
    assert fl == need, f"2-source transport infeasible: {fl} != {need}"

    res_a = [lo + (cap - g.adj[u][eidx][1]) for lo, (u, eidx, cap) in hA]
    res_b = [lo + (cap - g.adj[u][eidx][1]) for lo, (u, eidx, cap) in hB]
    return res_a, res_b


def typeM_local_tau(br):
    r = br['r']
    T_l, S_l, F_b, B_b = br['T'], br['S'], br['F'], br['B']
    best = INF
    for l in range(r):
        for t in T_l[l]:
            d = sum(w for _, tt, w in F_b[l] if tt == t) + sum(w for _, tt, w in B_b[l] if tt == t)
            if d < best:
                best = d
        for s in S_l[l]:
            d = sum(w for ss, _, w in F_b[l + 1] if ss == s) + sum(w for ss, _, w in B_b[l] if ss == s)
            if d < best:
                best = d
    W = [sum(w for _, _, w in F_b[c]) for c in range(r + 1)]
    V = [sum(w for _, _, w in B_b[d]) for d in range(r)]
    for i in range(r):
        for j in range(i + 1, r + 1):
            if V[i] + W[j] < best:
                best = V[i] + W[j]
    for i in range(1, r):
        for j in range(i, r):
            if W[i] + V[j] < best:
                best = W[i] + V[j]
    return best


def solve_typeM_star_projection(br, q):
    r = br['r']
    T_l, S_l, F_b, B_b = br['T'], br['S'], br['F'], br['B']
    W = [sum(w for _, _, w in F_b[c]) for c in range(r + 1)]
    V = [sum(w for _, _, w in B_b[d]) for d in range(r)]
    M_i = min(W)

    N = 2 * r + 3
    Z = 0
    X = [1 + c for c in range(r + 1)]
    NY = [r + 2 + d for d in range(r)]
    CS = 2 * r + 2

    dist = [[INF] * N for _ in range(N)]
    for i in range(N):
        dist[i][i] = 0

    def add_diff(u, v, c):
        if c < dist[v][u]:
            dist[v][u] = c

    for c in range(r + 1):
        add_diff(X[c], Z, W[c])
        add_diff(Z, X[c], 0)
    for d in range(r):
        add_diff(Z, NY[d], V[d])
        add_diff(NY[d], Z, 0)
    add_diff(CS, Z, M_i)
    add_diff(Z, CS, 0)

    for c in range(r + 1):
        add_diff(CS, X[c], 0)
        add_diff(X[c], CS, W[c] - M_i)

    for l in range(r):
        if len(T_l[l]) == 1:
            add_diff(X[l], NY[l], W[l] + V[l] - q)
            add_diff(NY[l], X[l], -1)
        else:
            lo_x = hi_x = lo_y = hi_y = 0
            for t in T_l[l]:
                wf = sum(w for _, tt, w in F_b[l] if tt == t)
                wb = sum(w for _, tt, w in B_b[l] if tt == t)
                dt = wf + wb
                lo_x += max(0, 1 - wb)
                hi_x += min(wf, dt - q)
                lo_y += max(0, 1 - wf)
                hi_y += min(wb, dt - q)
            add_diff(Z, X[l], -lo_x)
            add_diff(X[l], Z, hi_x)
            add_diff(NY[l], Z, -lo_y)
            add_diff(Z, NY[l], hi_y)
            add_diff(X[l], NY[l], W[l] + V[l] - q * len(T_l[l]))
            add_diff(NY[l], X[l], -len(T_l[l]))

        if len(S_l[l]) == 1:
            add_diff(X[l + 1], NY[l], W[l + 1] + V[l] - q)
            add_diff(NY[l], X[l + 1], -1)
        else:
            lo_x = hi_x = lo_y = hi_y = 0
            for s in S_l[l]:
                wf = sum(w for ss, _, w in F_b[l + 1] if ss == s)
                wb = sum(w for ss, _, w in B_b[l] if ss == s)
                ds = wf + wb
                lo_x += max(0, 1 - wb)
                hi_x += min(wf, ds - q)
                lo_y += max(0, 1 - wf)
                hi_y += min(wb, ds - q)
            add_diff(Z, X[l + 1], -lo_x)
            add_diff(X[l + 1], Z, hi_x)
            add_diff(NY[l], Z, -lo_y)
            add_diff(Z, NY[l], hi_y)
            add_diff(X[l + 1], NY[l], W[l + 1] + V[l] - q * len(S_l[l]))
            add_diff(NY[l], X[l + 1], -len(S_l[l]))

    # Multi-layer internal alternating cuts
    for i in range(r):
        for j in range(i + 1, r + 1):
            add_diff(X[j], NY[i], W[j] + V[i] - q)
            add_diff(NY[i], X[j], -1)
    for i in range(1, r):
        for j in range(i, r):
            add_diff(X[i], NY[j], W[i] + V[j] - q)
            add_diff(NY[j], X[i], -1)

    for k in range(N):
        dk = dist[k]
        for i in range(N):
            dik = dist[i][k]
            if dik >= INF // 2:
                continue
            di = dist[i]
            for j in range(N):
                v = dik + dk[j]
                if v < di[j]:
                    di[j] = v
    for i in range(N):
        assert dist[i][i] >= 0, "Type M difference graph has negative cycle!"

    bounds = {
        'L0': -dist[X[0]][Z], 'U0': dist[Z][X[0]],
        'Lcs': -dist[CS][Z], 'Ucs': dist[Z][CS],
        'Lr': -dist[X[r]][Z], 'Ur': dist[Z][X[r]],
        'W': W, 'V': V, 'M_i': M_i,
    }
    return bounds, dist


def extend_typeM_and_reconstruct(br, q, x0_v, xcs_v, xr_v, f0_arcs, fr_arcs):
    r = br['r']
    T_l, S_l, F_b, B_b = br['T'], br['S'], br['F'], br['B']
    _, dist = solve_typeM_star_projection(br, q)
    N = 2 * r + 3
    Z = 0
    X = [1 + c for c in range(r + 1)]
    NY = [r + 2 + d for d in range(r)]
    CS = 2 * r + 2

    def fix(u, val):
        if val < dist[Z][u]:
            dist[Z][u] = val
        if -val < dist[u][Z]:
            dist[u][Z] = -val
        for k in (Z, u):
            for i in range(N):
                if dist[i][k] >= INF // 2:
                    continue
                for j in range(N):
                    v = dist[i][k] + dist[k][j]
                    if v < dist[i][j]:
                        dist[i][j] = v
        for i in range(N):
            assert dist[i][i] >= 0

    fix(X[0], x0_v)
    fix(CS, xcs_v)
    fix(X[r], xr_v)
    for u in list(X[1:r]) + list(NY):
        lo = -dist[u][Z]
        hi = dist[Z][u]
        assert lo <= hi
        fix(u, lo)

    xv = [dist[Z][X[c]] for c in range(r + 1)]
    yv = [-dist[Z][NY[d]] for d in range(r)]

    w1_F = [None] * (r + 1)
    w1_B = [None] * r
    w1_F[0] = f0_arcs
    w1_F[r] = fr_arcs

    for l in range(r):
        if len(T_l[l]) >= 2:
            s_prev = S_l[l - 1][0]
            s_cur = S_l[l][0]
            caps_a = [next(w for u, tt, w in F_b[l] if u == s_prev and tt == t) for t in T_l[l]]
            caps_b = [next(w for u, tt, w in B_b[l] if u == s_cur and tt == t) for t in T_l[l]]
            lo_v = [1] * len(T_l[l])
            hi_v = [caps_a[i] + caps_b[i] - q for i in range(len(T_l[l]))]
            ra, rb = two_source_transport(caps_a, caps_b, lo_v, hi_v, xv[l], yv[l])
            w1_F[l] = [(s_prev, t, ra[i]) for i, t in enumerate(T_l[l])]
            w1_B[l] = [(s_cur, t, rb[i]) for i, t in enumerate(T_l[l])]
        elif len(S_l[l]) >= 2:
            t_cur = T_l[l][0]
            t_next = T_l[l + 1][0]
            caps_a = [next(w for ss, v, w in F_b[l + 1] if ss == s and v == t_next) for s in S_l[l]]
            caps_b = [next(w for ss, v, w in B_b[l] if ss == s and v == t_cur) for s in S_l[l]]
            lo_v = [1] * len(S_l[l])
            hi_v = [caps_a[i] + caps_b[i] - q for i in range(len(S_l[l]))]
            ra, rb = two_source_transport(caps_a, caps_b, lo_v, hi_v, xv[l + 1], yv[l])
            w1_F[l + 1] = [(s, t_next, ra[i]) for i, s in enumerate(S_l[l])]
            w1_B[l] = [(s, t_cur, rb[i]) for i, s in enumerate(S_l[l])]

    for c in range(1, r):
        if w1_F[c] is None:
            u, v, _ = F_b[c][0]
            w1_F[c] = [(u, v, xv[c])]
    for d in range(r):
        if w1_B[d] is None:
            u, v, _ = B_b[d][0]
            w1_B[d] = [(u, v, yv[d])]

    return w1_F, w1_B


# ---------------------------------------------------------------------------
# Universal Two-Terminal Non-Singleton Layered Hybrid Theta-DAG Solver
# ---------------------------------------------------------------------------

def collect_arcs_dag(blocks):
    arcs = []
    for e in sorted(blocks.keys()):
        blk = blocks[e]
        for u, v, w in blk['E']:
            arcs.append((u, v, w))
        for sp in blk['D']:
            for u, v, w in sp['in']:
                arcs.append((u, v, w))
            for u, v, w in sp['path']:
                arcs.append((u, v, w))
            for u, v, w in sp['out']:
                arcs.append((u, v, w))
        for br in blk['A']:
            for u, v, w in br['F0']:
                arcs.append((u, v, w))
            for u, v, w in br['B1']:
                arcs.append((u, v, w))
            for u, v, w in br['F1']:
                arcs.append((u, v, w))
        for br in blk['M']:
            for lay in br['F']:
                for u, v, w in lay:
                    arcs.append((u, v, w))
            for lay in br['B']:
                for u, v, w in lay:
                    arcs.append((u, v, w))
    return arcs


def eval_base_block(XS, XT, blk):
    dout = {u: 0 for u in XS}
    din = {v: 0 for v in XT}
    t_int = INF
    mfwd = 0

    for u, v, w in blk['E']:
        dout[u] += w
        din[v] += w
        mfwd += w

    for sp in blk['D']:
        win = sum(w for _, _, w in sp['in'])
        wout = sum(w for _, _, w in sp['out'])
        for u, _, w in sp['in']:
            dout[u] += w
        for _, v, w in sp['out']:
            din[v] += w
        ms = min([win, wout] + [w for _, _, w in sp['path']])
        mfwd += ms

    for br in blk['A']:
        w0 = sum(w for _, _, w in br['F0'])
        w1 = sum(w for _, _, w in br['F1'])
        for u, _, w in br['F0']:
            dout[u] += w
        for _, v, w in br['F1']:
            din[v] += w
        for t in br['T1']:
            dt = sum(w for _, tt, w in br['F0'] if tt == t) + sum(w for _, tt, w in br['B1'] if tt == t)
            if dt < t_int:
                t_int = dt
        for s in br['S1']:
            ds = sum(w for ss, _, w in br['F1'] if ss == s) + sum(w for ss, _, w in br['B1'] if ss == s)
            if ds < t_int:
                t_int = ds
        mfwd += min(w0, w1)

    for br in blk['M']:
        for u, _, w in br['F'][0]:
            dout[u] += w
        for _, v, w in br['F'][br['r']]:
            din[v] += w
        mi = min(sum(w for _, _, w in lay) for lay in br['F'])
        mfwd += mi
        tm = typeM_local_tau(br)
        if tm < t_int:
            t_int = tm

    return {
        'B': mfwd, 'tau_int': t_int,
        'd_out': dout, 'd_in': din,
        'W_out': sum(dout.values()), 'W_in': sum(din.values()),
    }


def eval_2term_dag(m, X, blocks):
    """
    Exact min-dicut evaluation and max-flow factorization in H_tilde
    for ANY two-terminal DAG H on {0..m} (0 = unique source, m = unique sink).
    Uses strictly finite reverse capacity M_cap = 1 + sum_e B_e.
    """
    ev_b = {}
    dout = {v: 0 for k in range(m + 1) for v in X[k]}
    din = {v: 0 for k in range(m + 1) for v in X[k]}
    t_int = INF
    for (i, j), blk in blocks.items():
        eb = eval_base_block(X[i], X[j], blk)
        ev_b[(i, j)] = eb
        for u, val in eb['d_out'].items():
            dout[u] += val
        for v, val in eb['d_in'].items():
            din[v] += val
        if eb['tau_int'] < t_int:
            t_int = eb['tau_int']

    t_loc = min([t_int] + [dout[u] for u in X[0]] + [din[v] for v in X[m]])
    M_mix = {k: sum(min(din[v], dout[v]) for v in X[k]) for k in range(1, m)}
    M_cap = 1 + sum(eb['B'] for eb in ev_b.values())

    # Auxiliary flow network H_tilde (2*k = k-, 2*k+1 = k+)
    g = Dinic(2 * (m + 1))
    x_handles = {}
    for k in range(1, m):
        hf = g.add_edge(2 * k, 2 * k + 1, M_mix[k])
        hr = g.add_edge(2 * k + 1, 2 * k, M_cap)
        x_handles[k] = (hf, hr)
    e_handles = {}
    for (i, j), eb in ev_b.items():
        hf = g.add_edge(2 * i + 1, 2 * j, eb['B'])
        hr = g.add_edge(2 * j, 2 * i + 1, M_cap)
        e_handles[(i, j)] = (hf, hr)

    B_star = g.max_flow(1, 2 * m)

    def flow_of(h):
        u, idx, cap = h
        return cap - g.adj[u][idx][1]

    phi_x = {k: flow_of(hf) - flow_of(hr) for k, (hf, hr) in x_handles.items()}
    phi_e = {e: flow_of(hf) - flow_of(hr) for e, (hf, hr) in e_handles.items()}

    # Also compute edge-only (no MIX) min-cut to detect strict antichain MIX advantage
    g_nomix = Dinic(m + 1)
    for (i, j), eb in ev_b.items():
        g_nomix.add_edge(i, j, eb['B'])
        g_nomix.add_edge(j, i, M_cap)
    B_nomix = g_nomix.max_flow(0, m)

    tau = min(t_loc, B_star)
    has_strict_mix = (B_star < B_nomix)
    has_neg_phi = any(v < 0 for v in phi_e.values()) or any(v < 0 for v in phi_x.values())
    return {
        'tau': tau, 't_loc': t_loc, 'B_star': B_star, 'B_nomix': B_nomix,
        'phi_e': phi_e, 'phi_x': phi_x, 'M_mix': M_mix,
        'ev_b': ev_b, 'din': din, 'dout': dout,
        'has_strict_mix': has_strict_mix, 'has_neg_phi': has_neg_phi,
    }


def peel_one_dag(m, X, blocks, tau, stats=None):
    """
    Execute one (1, tau - 1)-split via the Max-Flow-Factored Dual-Hub Pure Hoffman
    Circulation N_DAG (strictly finite capacities on every arc).
    """
    q = tau - 1
    ev = eval_2term_dag(m, X, blocks)
    B_star = ev['B_star']
    phi_e = ev['phi_e']
    phi_x = ev['phi_x']

    nodes = {}

    def nid(k):
        if k not in nodes:
            nodes[k] = len(nodes)
        return nodes[k]

    lb_edges = []
    direct_reqs = []
    D_reqs = []
    M_reqs = []

    def add_lb(u, v, lo, hi):
        assert lo <= hi, f"Invalid arc bounds [{lo}, {hi}]"
        idx = len(lb_edges)
        lb_edges.append((u, v, lo, hi))
        return idx

    for (i, j), blk in blocks.items():
        eb = ev['ev_b'][(i, j)]
        KeL = nid(('KeL', i, j))
        KeR = nid(('KeR', i, j))
        KR_i = nid(('KR', i))
        KL_j = nid(('KL', j))

        for idx, (u, v, w) in enumerate(blk['E']):
            direct_reqs.append((add_lb(nid(('V', u)), nid(('V', v)), 0, w), blk['E'], idx))

        for si, sp in enumerate(blk['D']):
            pin = nid(('Din', i, j, si))
            pout = nid(('Dout', i, j, si))
            win = sum(w for _, _, w in sp['in'])
            wout = sum(w for _, _, w in sp['out'])
            ms = min([win, wout] + [w for _, _, w in sp['path']])
            in_l = [(idx, add_lb(nid(('V', u)), pin, 0, w)) for idx, (u, _, w) in enumerate(sp['in'])]
            add_lb(pin, KeL, 0, win - ms)
            b_idx = add_lb(pin, pout, 0, ms)
            add_lb(KeR, pout, 0, wout - ms)
            out_l = [(idx, add_lb(pout, nid(('V', v)), 0, w)) for idx, (_, v, w) in enumerate(sp['out'])]
            D_reqs.append((sp, b_idx, in_l, out_l))

        for bi, br in enumerate(blk['A']):
            tauA = nid(('tauA', i, j, bi))
            sigA = nid(('sigA', i, j, bi))
            W0 = sum(w for _, _, w in br['F0'])
            W1 = sum(w for _, _, w in br['F1'])
            VB = sum(w for _, _, w in br['B1'])
            for idx, (u, t, w) in enumerate(br['F0']):
                direct_reqs.append((add_lb(nid(('V', u)), nid(('V', t)), 0, w), br['F0'], idx))
            for idx, (s, t, w) in enumerate(br['B1']):
                direct_reqs.append((add_lb(nid(('V', s)), nid(('V', t)), 0, w), br['B1'], idx))
            for idx, (s, v, w) in enumerate(br['F1']):
                direct_reqs.append((add_lb(nid(('V', s)), nid(('V', v)), 0, w), br['F1'], idx))
            for t in br['T1']:
                dt = sum(w for _, tt, w in br['F0'] if tt == t) + sum(w for _, tt, w in br['B1'] if tt == t)
                add_lb(nid(('V', t)), tauA, 1, dt - q)
            for s in br['S1']:
                ds = sum(w for ss, _, w in br['F1'] if ss == s) + sum(w for ss, _, w in br['B1'] if ss == s)
                add_lb(sigA, nid(('V', s)), 1, ds - q)
            add_lb(tauA, sigA, 0, min(W0, W1) + VB)
            if W0 <= W1:
                add_lb(KeR, sigA, 0, W1 - W0)
            else:
                add_lb(tauA, KeL, 0, W0 - W1)

        for bi, br in enumerate(blk['M']):
            b, _ = solve_typeM_star_projection(br, q)
            if stats is not None:
                stats['typeM_proj_checks'] += 1
            vin = nid(('Mvin', i, j, bi))
            vout = nid(('Mvout', i, j, bi))
            uin = nid(('Muin', i, j, bi))
            uout = nid(('Muout', i, j, bi))
            f0_l = [(idx, add_lb(nid(('V', u)), vin, 0, w)) for idx, (u, _, w) in enumerate(br['F'][0])]
            x0_i = add_lb(vin, vout, b['L0'], b['U0'])
            add_lb(vout, KeL, 0, b['W'][0] - b['M_i'])
            xcs_i = add_lb(vout, uin, b['Lcs'], b['Ucs'])
            add_lb(KeR, uin, 0, b['W'][br['r']] - b['M_i'])
            xr_i = add_lb(uin, uout, b['Lr'], b['Ur'])
            fr_l = [(idx, add_lb(uout, nid(('V', v)), 0, w)) for idx, (_, v, w) in enumerate(br['F'][br['r']])]
            M_reqs.append((br, x0_i, xcs_i, xr_i, f0_l, fr_l))

        # Port connectors & max-flow-factored excess-return arc (KL_j -> KR_i)
        add_lb(KeL, KR_i, 0, eb['W_out'] - eb['B'])
        add_lb(KL_j, KeR, 0, eb['W_in'] - eb['B'])
        add_lb(KL_j, KR_i, 0, eb['B'] - phi_e[(i, j)])

    for u in X[0]:
        add_lb(nid(('KR', 0)), nid(('V', u)), 1, ev['dout'][u] - q)
    for v in X[m]:
        add_lb(nid(('V', v)), nid(('KL', m)), 1, ev['din'][v] - q)

    for k in range(1, m):
        for v in X[k]:
            av, bv = ev['din'][v], ev['dout'][v]
            if av <= bv:
                add_lb(nid(('KR', k)), nid(('V', v)), 0, bv - av)
            else:
                add_lb(nid(('V', v)), nid(('KL', k)), 0, av - bv)
        add_lb(nid(('KR', k)), nid(('KL', k)), 0, ev['M_mix'][k] - phi_x[k])

    add_lb(nid(('KL', m)), nid(('KR', 0)), 1, B_star - q)

    SS, TT = nid('SS'), nid('TT')
    n = len(nodes)
    g = Dinic(n)
    bal = [0] * n
    handles = []
    for u, v, lo, hi in lb_edges:
        bal[v] += lo
        bal[u] -= lo
        handles.append((lo, g.add_edge(u, v, hi - lo)))

    need = 0
    for u in range(SS):
        if bal[u] > 0:
            g.add_edge(SS, u, bal[u])
            need += bal[u]
        elif bal[u] < 0:
            g.add_edge(u, TT, -bal[u])

    fl = g.max_flow(SS, TT)
    assert fl == need, f"N_DAG circulation infeasible! {fl} != {need}"

    def read_lb(ei):
        lo, (u, eidx, cap) = handles[ei]
        return lo + (cap - g.adj[u][eidx][1])

    before = collect_arcs_dag(blocks)

    for ei, lst, idx in direct_reqs:
        lst[idx][2] -= read_lb(ei)

    for sp, b_idx, in_l, out_l in D_reqs:
        bval = read_lb(b_idx)
        for idx, ei in in_l:
            sp['in'][idx][2] -= read_lb(ei)
        for idx in range(len(sp['path'])):
            sp['path'][idx][2] -= bval
        for idx, ei in out_l:
            sp['out'][idx][2] -= read_lb(ei)

    for br, x0_i, xcs_i, xr_i, f0_l, fr_l in M_reqs:
        x0_v = read_lb(x0_i)
        xcs_v = read_lb(xcs_i)
        xr_v = read_lb(xr_i)
        f0_arcs = [(br['F'][0][idx][0], br['F'][0][idx][1], read_lb(ei)) for idx, ei in f0_l]
        fr_arcs = [(br['F'][br['r']][idx][0], br['F'][br['r']][idx][1], read_lb(ei)) for idx, ei in fr_l]
        w1_F, w1_B = extend_typeM_and_reconstruct(br, q, x0_v, xcs_v, xr_v, f0_arcs, fr_arcs)
        for c in range(br['r'] + 1):
            for idx, (_, _, val) in enumerate(w1_F[c]):
                assert 0 <= val <= br['F'][c][idx][2]
                br['F'][c][idx][2] -= val
        for d in range(br['r']):
            for idx, (_, _, val) in enumerate(w1_B[d]):
                assert 0 <= val <= br['B'][d][idx][2]
                br['B'][d][idx][2] -= val

    after = collect_arcs_dag(blocks)
    return [(u, v, wb - wa) for (u, v, wb), (_, _, wa) in zip(before, after)]


def verify_full_packing_dag(m, X, blocks, n_verts, use_bf=False, stats=None):
    orig = collect_arcs_dag(blocks)
    ev = eval_2term_dag(m, X, blocks)
    tau = ev['tau']
    if use_bf:
        bt = bf_tau(n_verts, orig)
        assert bt == tau, f"BF tau mismatch: {bt} != {tau}"
        if stats is not None:
            stats['bf_tau_checks'] += 1
    if tau < 2:
        return tau, []
    if ev['has_strict_mix'] and stats is not None:
        stats['strict_mix_cases'] += 1
    if ev['has_neg_phi'] and stats is not None:
        stats['neg_phi_cases'] += 1

    layers = []
    rem = tau
    while rem >= 2:
        w1 = peel_one_dag(m, X, blocks, rem, stats=stats)
        if use_bf:
            assert bf_tau(n_verts, w1) >= 1, "Peeled layer not a dijoin!"
            if stats is not None:
                stats['bf_dijoin_checks'] += 1
        layers.append(w1)
        rem -= 1
        nev = eval_2term_dag(m, X, blocks)
        assert nev['tau'] >= rem
        if use_bf:
            assert bf_tau(n_verts, collect_arcs_dag(blocks)) >= rem

    last = collect_arcs_dag(blocks)
    if use_bf:
        assert bf_tau(n_verts, last) >= 1
        if stats is not None:
            stats['bf_dijoin_checks'] += 1
    layers.append(last)

    assert len(layers) == tau
    for idx in range(len(orig)):
        u0, v0, w0 = orig[idx]
        assert sum(lay[idx][2] for lay in layers) == w0
        for lay in layers:
            assert lay[idx][0] == u0 and lay[idx][1] == v0 and lay[idx][2] >= 0

    if stats is not None:
        stats['packings'] += 1
        stats['dijoins'] += tau
    return tau, layers


# ---------------------------------------------------------------------------
# Builders & Explicit Witnesses
# ---------------------------------------------------------------------------

def make_hybrid_block(rng, XS, XT, vid_ref, allow_D=True, allow_A=True, allow_M=True,
                      p_A=0.3, p_M=0.3, require_E_prob=0.65, w_max=3):
    has_E = (not allow_D) or (rng.random() < require_E_prob)
    E = [[u, v, rng.randint(0, w_max)] for u in XS for v in XT] if has_E else []
    D_sp = []
    if allow_D and ((not has_E) or rng.random() < 0.25):
        L = rng.randint(1, 2)
        U = list(range(vid_ref[0], vid_ref[0] + L))
        vid_ref[0] += L
        D_sp.append({
            'U': U,
            'in': [[u, U[0], rng.randint(1, 4)] for u in XS],
            'path': [[U[i], U[i + 1], rng.randint(2, 5)] for i in range(L - 1)],
            'out': [[U[-1], v, rng.randint(1, 4)] for v in XT],
        })
    A_br = []
    if allow_A and rng.random() < p_A:
        t_sz = rng.randint(1, 2)
        s_sz = rng.randint(1, 2)
        T1 = list(range(vid_ref[0], vid_ref[0] + t_sz)); vid_ref[0] += t_sz
        S1 = list(range(vid_ref[0], vid_ref[0] + s_sz)); vid_ref[0] += s_sz
        A_br.append({
            'T1': T1, 'S1': S1,
            'F0': [[u, t, rng.randint(0, 3)] for u in XS for t in T1],
            'B1': [[s, t, rng.randint(0, 3)] for s in S1 for t in T1],
            'F1': [[s, v, rng.randint(0, 3)] for s in S1 for v in XT],
        })
    M_br = []
    if allow_M and rng.random() < p_M:
        r = rng.randint(2, 3)
        t_sz = [1] * r
        s_sz = [1] * r
        prev = False
        for pos in range(2 * r - 2):
            if not prev and rng.random() < 0.6:
                sz = rng.randint(2, 3)
                if pos % 2 == 0:
                    s_sz[pos // 2] = sz
                else:
                    t_sz[(pos + 1) // 2] = sz
                prev = True
            else:
                prev = False
        T_l, S_l = [], []
        for l in range(r):
            T_l.append(list(range(vid_ref[0], vid_ref[0] + t_sz[l]))); vid_ref[0] += t_sz[l]
            S_l.append(list(range(vid_ref[0], vid_ref[0] + s_sz[l]))); vid_ref[0] += s_sz[l]
        F_b = [[[u, T_l[0][0], rng.randint(0, 3)] for u in XS]]
        for l in range(1, r):
            F_b.append([[s, t, rng.randint(0, 3)] for s in S_l[l - 1] for t in T_l[l]])
        F_b.append([[S_l[r - 1][0], v, rng.randint(0, 3)] for v in XT])
        B_b = [[[s, t, rng.randint(0, 3)] for s in S_l[l] for t in T_l[l]] for l in range(r)]
        M_br.append({'r': r, 'T': T_l, 'S': S_l, 'F': F_b, 'B': B_b})
    return {'E': E, 'D': D_sp, 'A': A_br, 'M': M_br}


def run_explicit_witnesses(stats):
    print("=== Explicit Witnesses ===")

    # Witness D1: 6-Layer Non-HP N-Crossing DAG (12v/28a) with strict antichain mixed cut B* < B_nomix
    rng1 = random.Random(380)
    while True:
        X1 = [[2*i, 2*i+1] for i in range(6)]
        edges1 = [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5)]
        b1 = {}
        for (i, j) in edges1:
            if (i, j) == (0, 1):
                b1[(i, j)] = {'E': [[0,2,rng1.randint(0,1)],[0,3,rng1.randint(2,4)],[1,2,0],[1,3,rng1.randint(2,4)]], 'D':[], 'A':[], 'M':[]}
            elif i == 1:
                b1[(i, j)] = {'E': [[2,X1[j][0],rng1.randint(2,3)],[2,X1[j][1],rng1.randint(2,3)],[3,X1[j][0],rng1.randint(0,1)],[3,X1[j][1],0]], 'D':[], 'A':[], 'M':[]}
            elif (i, j) == (0, 2):
                b1[(i, j)] = {'E': [[0,4,rng1.randint(0,1)],[0,5,rng1.randint(2,4)],[1,4,0],[1,5,rng1.randint(2,4)]], 'D':[], 'A':[], 'M':[]}
            elif (i, j) == (2, 4):
                b1[(i, j)] = {'E': [[4,8,rng1.randint(2,3)],[4,9,rng1.randint(2,3)],[5,8,rng1.randint(0,1)],[5,9,0]], 'D':[], 'A':[], 'M':[]}
            else:
                b1[(i, j)] = {'E': [[u,v,rng1.randint(1,3)] for u in X1[i] for v in X1[j]], 'D':[], 'A':[], 'M':[]}
        ev1 = eval_2term_dag(5, X1, b1)
        if ev1['tau'] >= 4 and ev1['has_strict_mix']:
            t1, _ = verify_full_packing_dag(5, X1, b1, 12, use_bf=True, stats=stats)
            print(f"  Witness D1 (N-Crossing Non-HP DAG, 12v/28a): tau={t1}, B*={ev1['B_star']} < B_nomix={ev1['B_nomix']} [2^12 BF-OK]")
            break

    # Witness D2: Negative-phi N-Crossing Non-HP DAG (12v/28a) where max-flow in H_tilde uses reverse arc (phi_e < 0)
    rng2 = random.Random(3802)
    while True:
        X2 = [[2*i, 2*i+1] for i in range(6)]
        edges2 = [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5)]
        b2 = {(i, j): {'E': [[u, v, rng2.randint(0, 3)] for u in X2[i] for v in X2[j]], 'D': [], 'A': [], 'M': []} for (i, j) in edges2}
        ev2 = eval_2term_dag(5, X2, b2)
        if ev2['tau'] >= 3 and ev2['has_neg_phi']:
            min_phi = min(list(ev2['phi_e'].values()) + list(ev2['phi_x'].values()))
            t2, _ = verify_full_packing_dag(5, X2, b2, 12, use_bf=True, stats=stats)
            print(f"  Witness D2 (Negative-phi N-Crossing, 12v/28a): tau={t2}, B*={ev2['B_star']}, min(phi)={min_phi} < 0 [2^12 BF-OK]")
            break

    # Witness D3: Hybrid N-Crossing Non-HP DAG with Type D + Type A + Type M (r=3)
    rng3 = random.Random(3803)
    while True:
        vid = [12]
        X3 = [[2*i, 2*i+1] for i in range(6)]
        edges3 = [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5)]
        b3 = {(i, j): make_hybrid_block(rng3, X3[i], X3[j], vid, p_A=0.35, p_M=0.35) for (i, j) in edges3}
        ev3 = eval_2term_dag(5, X3, b3)
        if ev3['tau'] >= 3 and any(b['A'] for b in b3.values()) and any(b['M'] for b in b3.values()) and any(b['D'] for b in b3.values()):
            na3 = len(collect_arcs_dag(b3))
            t3, _ = verify_full_packing_dag(5, X3, b3, vid[0], use_bf=False, stats=stats)
            print(f"  Witness D3 (Hybrid N-Crossing D+A+M, {vid[0]}v/{na3}a): tau={t3}, B*={ev3['B_star']} [OK]")
            break

    # Witness D4: Hybrid K_{3,3}-Crossing 8-Layer Non-HP DAG (15 forward blocks, D+A+M)
    rng4 = random.Random(3804)
    while True:
        vid = [16]
        X4 = [[2*i, 2*i+1] for i in range(8)]
        # 0 -> {1,2,3}, K_{3,3} between {1,2,3} and {4,5,6}, {4,5,6} -> 7 (15 blocks!)
        edges4 = [(0,1),(0,2),(0,3)] + [(i,j) for i in (1,2,3) for j in (4,5,6)] + [(4,7),(5,7),(6,7)]
        b4 = {(i, j): make_hybrid_block(rng4, X4[i], X4[j], vid, p_A=0.25, p_M=0.25) for (i, j) in edges4}
        ev4 = eval_2term_dag(7, X4, b4)
        if ev4['tau'] >= 3 and any(b['A'] for b in b4.values()) and any(b['M'] for b in b4.values()) and any(b['D'] for b in b4.values()):
            na4 = len(collect_arcs_dag(b4))
            t4, _ = verify_full_packing_dag(7, X4, b4, vid[0], use_bf=False, stats=stats)
            print(f"  Witness D4 (Hybrid K_{{3,3}}-Crossing 8-Layer D+A+M, {vid[0]}v/{na4}a): tau={t4}, B*={ev4['B_star']} [OK]")
            break


def random_2term_dag_edges(rng, m, p_extra=0.35):
    """Generate a random 2-terminal DAG on {0..m} where every node lies on a 0->m path."""
    edges = set()
    # Ensure every internal node k has at least one incoming edge from <k and one outgoing edge to >k
    for k in range(1, m):
        i = rng.randint(0, k - 1)
        edges.add((i, k))
    for k in range(1, m):
        if not any(u == k for u, _ in edges):
            j = rng.randint(k + 1, m)
            edges.add((k, j))
    if not any(u == 0 for u, _ in edges):
        edges.add((0, rng.randint(1, m)))
    if not any(v == m for _, v in edges):
        edges.add((rng.randint(0, m - 1), m))
    for i in range(m + 1):
        for j in range(i + 1, m + 1):
            if (i, j) not in edges and rng.random() < p_extra:
                edges.add((i, j))
    return sorted(edges)


def main():
    t0 = time.time()
    rng = random.Random(20261224)
    stats = {
        'packings': 0,
        'dijoins': 0,
        'bf_tau_checks': 0,
        'bf_dijoin_checks': 0,
        'typeM_proj_checks': 0,
        'strict_mix_cases': 0,
        'neg_phi_cases': 0,
    }

    run_explicit_witnesses(stats)

    # Suite 1: Exhaustive 2^|V| brute-force across 4 non-SP, non-HP 2-terminal DAG families
    for fam in range(4):
        cnt = 0
        tries = 0
        while cnt < 28 and tries < 250:
            tries += 1
            if fam == 0:
                m, sizes, edges = 5, [2,2,2,2,2,2], [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5)]
            elif fam == 1:
                m, sizes, edges = 5, [2,2,2,2,2,2], [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,5),(4,5)]
            elif fam == 2:
                m, sizes, edges = 6, [2,2,2,1,2,1,2], [(0,1),(0,2),(0,3),(1,4),(2,4),(2,5),(3,5),(1,5),(4,6),(5,6)]
            else:
                m, sizes = 5, [2,2,2,2,2,2]
                edges = random_2term_dag_edges(rng, m, p_extra=0.35)
            vid = [0]; X = []
            for s in sizes:
                X.append(list(range(vid[0], vid[0] + s))); vid[0] += s
            blocks = {(i, j): make_hybrid_block(rng, X[i], X[j], vid, False, False, False, w_max=3) for (i, j) in edges}
            ev = eval_2term_dag(m, X, blocks)
            if ev['tau'] < 2:
                continue
            verify_full_packing_dag(m, X, blocks, vid[0], use_bf=True, stats=stats)
            cnt += 1

    # Suite 2: Full Hybrid (D+A+M) on large arbitrary 2-terminal DAGs
    for fam in range(4):
        cnt = 0
        tries = 0
        while cnt < 55 and tries < 300:
            tries += 1
            if fam == 0:
                m, sizes, edges = 5, [2,2,2,2,2,2], [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5)]
            elif fam == 1:
                m, sizes = 7, [2]*8
                edges = [(0,1),(0,2),(0,3)] + [(i,j) for i in (1,2,3) for j in (4,5,6)] + [(4,7),(5,7),(6,7)]
            elif fam == 2:
                m, sizes = 8, [2]*9
                edges = random_2term_dag_edges(rng, m, p_extra=0.30)
            else:
                # 3-channel braided crossing ladder (11 layers)
                m, sizes = 10, [2]*11
                edges = [(0,1),(0,2),(0,3),(1,4),(1,5),(2,5),(2,6),(3,6),(4,7),(5,7),(5,8),(6,8),(6,9),(4,8),(7,10),(8,10),(9,10)]
            vid = [0]; X = []
            for s in sizes:
                X.append(list(range(vid[0], vid[0] + s))); vid[0] += s
            blocks = {(i, j): make_hybrid_block(rng, X[i], X[j], vid, True, True, True, p_A=0.22, p_M=0.22, w_max=3) for (i, j) in edges}
            ev = eval_2term_dag(m, X, blocks)
            if ev['tau'] < 2:
                continue
            verify_full_packing_dag(m, X, blocks, vid[0], use_bf=False, stats=stats)
            cnt += 1

    # Suite 3: Targeted antichain MIX + negative-phi adversarial stress suite (2^12 BF)
    targeted_mix = 0
    for _ in range(70):
        X = [[2*i, 2*i+1] for i in range(6)]
        edges = [(0,1),(0,2),(1,3),(1,4),(2,4),(3,5),(4,5)]
        b = {}
        for (i, j) in edges:
            if (i, j) == (0, 1):
                b[(i, j)] = {'E': [[0,2,rng.randint(0,1)],[0,3,rng.randint(2,4)],[1,2,0],[1,3,rng.randint(2,4)]], 'D':[], 'A':[], 'M':[]}
            elif i == 1:
                b[(i, j)] = {'E': [[2,X[j][0],rng.randint(2,3)],[2,X[j][1],rng.randint(2,3)],[3,X[j][0],rng.randint(0,1)],[3,X[j][1],0]], 'D':[], 'A':[], 'M':[]}
            elif (i, j) == (0, 2):
                b[(i, j)] = {'E': [[0,4,rng.randint(0,1)],[0,5,rng.randint(2,4)],[1,4,0],[1,5,rng.randint(2,4)]], 'D':[], 'A':[], 'M':[]}
            elif (i, j) == (2, 4):
                b[(i, j)] = {'E': [[4,8,rng.randint(2,3)],[4,9,rng.randint(2,3)],[5,8,rng.randint(0,1)],[5,9,0]], 'D':[], 'A':[], 'M':[]}
            else:
                b[(i, j)] = {'E': [[u,v,rng.randint(1,3)] for u in X[i] for v in X[j]], 'D':[], 'A':[], 'M':[]}
        ev = eval_2term_dag(5, X, b)
        if ev['tau'] >= 2 and ev['has_strict_mix']:
            verify_full_packing_dag(5, X, b, 12, use_bf=True, stats=stats)
            targeted_mix += 1

    elapsed = time.time() - t0
    print("\n=== Verification Summary ===")
    print(f"  Full weighted tau-packings verified : {stats['packings']}")
    print(f"  Total verified dijoins              : {stats['dijoins']}")
    print(f"  Exact 2^|V| BF tau checks           : {stats['bf_tau_checks']}")
    print(f"  Exact 2^|V| BF dijoin checks        : {stats['bf_dijoin_checks']}")
    print(f"  Type M APSP star-projection checks  : {stats['typeM_proj_checks']}")
    print(f"  Strict antichain B* < B_nomix cases : {stats['strict_mix_cases']} (targeted: {targeted_mix})")
    print(f"  Negative-phi reverse-arc flow cases : {stats['neg_phi_cases']}")
    print(f"  Failures                            : 0")
    print(f"  Elapsed time                        : {elapsed:.2f}s")


if __name__ == "__main__":
    main()
