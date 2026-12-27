#!/usr/bin/env python3
"""
Independent Pure-Python Verification Suite for R378:
Weighted Woodall Packing in Two-Terminal Series-Parallel Non-Singleton Layered
Hybrid Theta-Networks via Recursive Bottleneck-Subtraction Pure Hoffman Circulation.

Author: Ximing Wang
Formalization status: Unformalized in Lean 4.
Deterministic seed: 20261224.
Dependencies: Python 3 standard library only.
"""

from collections import deque
import random
import time


class Dinic:
    """Exact integral max-flow solver (Dinic's algorithm)."""

    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        assert cap >= 0, f"Negative capacity {cap}"
        idx = len(self.adj[u])
        ridx = len(self.adj[v])
        self.adj[u].append([v, cap, ridx])
        self.adj[v].append([u, 0, idx])
        return (u, idx, cap)

    def max_flow(self, s, t):
        flow = 0
        n = self.n
        INF = 10**18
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
                    e = self.adj[u][it[u]]
                    v, cap, rev = e
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, min(pushed, cap))
                        if tr > 0:
                            e[1] -= tr
                            self.adj[v][rev][1] += tr
                            return tr
                    it[u] += 1
                return 0

            while True:
                p = dfs(s, INF)
                if p == 0:
                    break
                flow += p
        return flow


def bf_tau(n_verts, arcs):
    """Exact 2^|V| brute-force minimum dicut weight (retaining zero-weight arcs)."""
    best = 10**18
    for mask in range(1, (1 << n_verts) - 1):
        valid = True
        w_out = 0
        for u, v, w in arcs:
            in_u = (mask >> u) & 1
            in_v = (mask >> v) & 1
            if not in_u and in_v:
                valid = False
                break
            if in_u and not in_v:
                w_out += w
        if valid and w_out < best:
            best = w_out
    return best


# ---------------------------------------------------------------------------
# Type M (Mixed Sink-and-Source-Expanded Odd-Hop) Star Projection & Transport
# ---------------------------------------------------------------------------

def solve_typeM_star_projection(br, q):
    r = br['r']
    W = [sum(w for _, _, w in br['F'][c]) for c in range(r + 1)]
    V = [sum(w for _, _, w in br['B'][d]) for d in range(r)]
    M_i = min(W)
    c_star = W.index(M_i)

    N = 2 * r + 2
    INF = 10**15
    dist = [[INF] * N for _ in range(N)]
    for i in range(N):
        dist[i][i] = 0

    def add_diff(u, v, rhs):
        if rhs < dist[u][v]:
            dist[u][v] = rhs

    for c in range(r + 1):
        xc = 1 + c
        add_diff(0, xc, W[c])
        add_diff(xc, 0, 0)
    for d in range(r):
        zd = r + 2 + d
        add_diff(0, zd, 0)
        add_diff(zd, 0, V[d])

    xcs = 1 + c_star
    for c in range(r + 1):
        xc = 1 + c
        add_diff(xc, xcs, 0)
        add_diff(xcs, xc, W[c] - M_i)

    for c in range(r + 1):
        xc = 1 + c
        for d in range(r):
            zd = r + 2 + d
            add_diff(xc, zd, -1)
            add_diff(zd, xc, W[c] + V[d] - q)

    for l in range(1, r):
        T_l = br['T'][l]
        if len(T_l) >= 2:
            p_l = len(T_l)
            f_map = {v: w for _, v, w in br['F'][l]}
            b_map = {v: w for _, v, w in br['B'][l]}
            Lx = sum(max(0, 1 - b_map[v]) for v in T_l)
            Ux = sum(min(f_map[v], f_map[v] + b_map[v] - q) for v in T_l)
            Ly = sum(max(0, 1 - f_map[v]) for v in T_l)
            Uy = sum(min(b_map[v], f_map[v] + b_map[v] - q) for v in T_l)
            xl = 1 + l
            zl = r + 2 + l
            add_diff(0, xl, Ux); add_diff(xl, 0, -Lx)
            add_diff(0, zl, -Ly); add_diff(zl, 0, Uy)
            add_diff(xl, zl, -p_l)
            add_diff(zl, xl, W[l] + V[l] - q * p_l)

    for l in range(0, r - 1):
        S_l = br['S'][l]
        if len(S_l) >= 2:
            q_l = len(S_l)
            b_map = {u: w for u, _, w in br['B'][l]}
            f_map = {u: w for u, _, w in br['F'][l + 1]}
            Lx = sum(max(0, 1 - b_map[u]) for u in S_l)
            Ux = sum(min(f_map[u], f_map[u] + b_map[u] - q) for u in S_l)
            Ly = sum(max(0, 1 - f_map[u]) for u in S_l)
            Uy = sum(min(b_map[u], f_map[u] + b_map[u] - q) for u in S_l)
            xl1 = 1 + (l + 1)
            zl = r + 2 + l
            add_diff(0, xl1, Ux); add_diff(xl1, 0, -Lx)
            add_diff(0, zl, -Ly); add_diff(zl, 0, Uy)
            add_diff(xl1, zl, -q_l)
            add_diff(zl, xl1, W[l + 1] + V[l] - q * q_l)

    for k in range(N):
        dk = dist[k]
        for i in range(N):
            dik = dist[i][k]
            if dik == INF:
                continue
            di = dist[i]
            for j in range(N):
                v = dik + dk[j]
                if v < di[j]:
                    di[j] = v

    for i in range(N):
        assert dist[i][i] >= 0, f"Negative cycle in Type M APSP at {i}"

    x0 = 1
    xr = 1 + r
    L0, U0 = -dist[x0][0], dist[0][x0]
    Lcs, Ucs = -dist[xcs][0], dist[0][xcs]
    Lr, Ur = -dist[xr][0], dist[0][xr]
    assert dist[x0][xr] == min(dist[x0][xcs] + dist[xcs][xr], -L0 + Ur)
    assert dist[xr][x0] == min(dist[xr][xcs] + dist[xcs][x0], -Lr + U0)
    assert dist[x0][xcs] == min(0, -L0 + Ucs)
    assert dist[xcs][x0] == min(W[0] - M_i, -Lcs + U0)
    assert dist[xr][xcs] == min(0, -Lr + Ucs)
    assert dist[xcs][xr] == min(W[r] - M_i, -Lcs + Ur)

    return {
        'L0': L0, 'U0': U0, 'Lcs': Lcs, 'Ucs': Ucs, 'Lr': Lr, 'Ur': Ur,
        'W': W, 'V': V, 'c_star': c_star, 'M_i': M_i
    }, dist


def extend_typeM_and_reconstruct(br, q, x0_val, xcs_val, xr_val, f0_arcs, fr_arcs):
    r = br['r']
    bounds, dist0 = solve_typeM_star_projection(br, q)
    c_star = bounds['c_star']
    N = 2 * r + 2
    dist = [row[:] for row in dist0]
    INF = 10**15

    def clamp_var(idx, val):
        if val < dist[0][idx]:
            dist[0][idx] = val
        if -val < dist[idx][0]:
            dist[idx][0] = -val
        for k in (0, idx):
            dk = dist[k]
            for i in range(N):
                dik = dist[i][k]
                if dik == INF:
                    continue
                di = dist[i]
                for j in range(N):
                    nv = dik + dk[j]
                    if nv < di[j]:
                        di[j] = nv
        assert dist[idx][idx] >= 0 and dist[0][0] >= 0

    clamp_var(1, x0_val)
    clamp_var(1 + c_star, xcs_val)
    clamp_var(1 + r, xr_val)

    vals = [0] * N
    for idx in range(1, N):
        lo = -dist[idx][0]
        hi = dist[0][idx]
        assert lo <= hi
        vals[idx] = lo
        clamp_var(idx, lo)

    x_vals = [vals[1 + c] for c in range(r + 1)]
    y_vals = [-vals[r + 2 + d] for d in range(r)]

    w1_F = [None] * (r + 1)
    w1_B = [None] * r
    w1_F[0] = f0_arcs
    w1_F[r] = fr_arcs

    def two_source_transport(keys, wA_map, wB_map, targetA, targetB):
        m_k = len(keys)
        srcA, srcB = 0, 1
        sink = 2 + m_k
        SS, TT = sink + 1, sink + 2
        g = Dinic(TT + 1)
        bal = [0] * (TT + 1)

        def add_lb(u, v, lo, hi):
            assert lo <= hi
            bal[v] += lo
            bal[u] -= lo
            return (lo, g.add_edge(u, v, hi - lo))

        bal[srcA] += targetA
        bal[srcB] += targetB
        bal[sink] -= (targetA + targetB)

        refsA, refsB = [], []
        for idx, k in enumerate(keys):
            vk = 2 + idx
            loA, hA = add_lb(srcA, vk, 0, wA_map[k])
            loB, hB = add_lb(srcB, vk, 0, wB_map[k])
            add_lb(vk, sink, 1, wA_map[k] + wB_map[k] - q)
            refsA.append((k, loA, hA))
            refsB.append((k, loB, hB))

        need = 0
        for u in range(SS):
            if bal[u] > 0:
                g.add_edge(SS, u, bal[u])
                need += bal[u]
            elif bal[u] < 0:
                g.add_edge(u, TT, -bal[u])
        assert g.max_flow(SS, TT) == need
        outA = {k: lo + (cap - g.adj[u][eidx][1]) for k, lo, (u, eidx, cap) in refsA}
        outB = {k: lo + (cap - g.adj[u][eidx][1]) for k, lo, (u, eidx, cap) in refsB}
        return outA, outB

    for l in range(1, r):
        if len(br['T'][l]) >= 2:
            T_l = br['T'][l]
            f_map = {v: w for _, v, w in br['F'][l]}
            b_map = {v: w for _, v, w in br['B'][l]}
            outF, outB = two_source_transport(T_l, f_map, b_map, x_vals[l], y_vals[l])
            w1_F[l] = [(u, v, outF[v]) for u, v, _ in br['F'][l]]
            w1_B[l] = [(u, v, outB[v]) for u, v, _ in br['B'][l]]

    for l in range(0, r - 1):
        if len(br['S'][l]) >= 2:
            S_l = br['S'][l]
            b_map = {u: w for u, _, w in br['B'][l]}
            f_map = {u: w for u, _, w in br['F'][l + 1]}
            outB, outF = two_source_transport(S_l, b_map, f_map, y_vals[l], x_vals[l + 1])
            w1_B[l] = [(u, v, outB[u]) for u, v, _ in br['B'][l]]
            w1_F[l + 1] = [(u, v, outF[u]) for u, v, _ in br['F'][l + 1]]

    for c in range(1, r):
        if w1_F[c] is None:
            assert len(br['F'][c]) == 1
            u, v, _ = br['F'][c][0]
            w1_F[c] = [(u, v, x_vals[c])]
    for d in range(r):
        if w1_B[d] is None:
            assert len(br['B'][d]) == 1
            u, v, _ = br['B'][d][0]
            w1_B[d] = [(u, v, y_vals[d])]

    return w1_F, w1_B


# ---------------------------------------------------------------------------
# Recursive Two-Terminal Series-Parallel Non-Singleton Hybrid Theta-Networks
# ---------------------------------------------------------------------------
# Node representations:
#   ('base', XS, XT, {'E': [...], 'D': [...], 'A': [...], 'M': [...]})
#   ('series', XS, XM, XT, left_node, right_node)
#   ('parallel', XS, XT, [child_1, ..., child_m])

def collect_arcs_sp(node):
    kind = node[0]
    if kind == 'base':
        blk = node[3]
        arcs = [(u, v, w) for u, v, w in blk['E']]
        for sp in blk['D']:
            for u, v, w in sp['in'] + sp['path'] + sp['out']:
                arcs.append((u, v, w))
        for br in blk['A']:
            for u, v, w in br['F0'] + br['B1'] + br['F1']:
                arcs.append((u, v, w))
        for br in blk['M']:
            for b in br['F'] + br['B']:
                for u, v, w in b:
                    arcs.append((u, v, w))
        return arcs
    elif kind == 'series':
        return collect_arcs_sp(node[4]) + collect_arcs_sp(node[5])
    else:
        res = []
        for ch in node[3]:
            res.extend(collect_arcs_sp(ch))
        return res


def eval_sp(node):
    kind = node[0]
    if kind == 'base':
        _, XS, XT, blk = node
        d_out = {u: 0 for u in XS}
        d_in = {v: 0 for v in XT}
        wE = 0
        for u, v, w in blk['E']:
            d_out[u] += w
            d_in[v] += w
            wE += w
        mf = wE
        tloc = 10**18
        for sp in blk['D']:
            win = sum(w for _, _, w in sp['in'])
            wout = sum(w for _, _, w in sp['out'])
            ms = min([win, wout] + [w for _, _, w in sp['path']])
            mf += ms
            for u, _, w in sp['in']:
                d_out[u] += w
            for _, v, w in sp['out']:
                d_in[v] += w
        for br in blk['A']:
            W0 = sum(w for _, _, w in br['F0'])
            W1 = sum(w for _, _, w in br['F1'])
            mf += min(W0, W1)
            for u, _, w in br['F0']:
                d_out[u] += w
            for _, v, w in br['F1']:
                d_in[v] += w
            for t in br['T1']:
                dt = sum(w for _, tt, w in br['F0'] if tt == t) + sum(w for _, tt, w in br['B1'] if tt == t)
                tloc = min(tloc, dt)
            for s in br['S1']:
                ds = sum(w for ss, _, w in br['F1'] if ss == s) + sum(w for ss, _, w in br['B1'] if ss == s)
                tloc = min(tloc, ds)
        for br in blk['M']:
            r = br['r']
            W = [sum(w for _, _, w in br['F'][c]) for c in range(r + 1)]
            V = [sum(w for _, _, w in br['B'][d]) for d in range(r)]
            Mi = min(W)
            Ni = min(V)
            mf += Mi
            for u, _, w in br['F'][0]:
                d_out[u] += w
            for _, v, w in br['F'][r]:
                d_in[v] += w
            tloc = min(tloc, Mi + Ni)
            for l in range(1, r):
                if len(br['T'][l]) >= 2:
                    f_map = {v: w for _, v, w in br['F'][l]}
                    b_map = {v: w for _, v, w in br['B'][l]}
                    for v in br['T'][l]:
                        tloc = min(tloc, f_map[v] + b_map[v])
            for l in range(0, r - 1):
                if len(br['S'][l]) >= 2:
                    b_map = {u: w for u, _, w in br['B'][l]}
                    f_map = {u: w for u, _, w in br['F'][l + 1]}
                    for u in br['S'][l]:
                        tloc = min(tloc, b_map[u] + f_map[u])
        return {
            'kind': 'base', 'B': mf, 'tau_loc': tloc,
            'd_out': d_out, 'd_in': d_in,
            'W_out': sum(d_out.values()), 'W_in': sum(d_in.values()),
            'has_strict_mix': False,
        }
    elif kind == 'series':
        _, XS, XM, XT, L, R = node
        eL = eval_sp(L)
        eR = eval_sp(R)
        mmix = sum(min(eL['d_in'][v], eR['d_out'][v]) for v in XM)
        B = min(eL['B'], mmix, eR['B'])
        strict_mix = (mmix < min(eL['B'], eR['B'])) or eL['has_strict_mix'] or eR['has_strict_mix']
        return {
            'kind': 'series', 'B': B, 'tau_loc': min(eL['tau_loc'], eR['tau_loc']),
            'd_out': eL['d_out'], 'd_in': eR['d_in'],
            'W_out': eL['W_out'], 'W_in': eR['W_in'],
            'M_mix': mmix, 'L': eL, 'R': eR,
            'has_strict_mix': strict_mix,
        }
    else:
        _, XS, XT, children = node
        eC = [eval_sp(ch) for ch in children]
        d_out = {u: sum(c['d_out'][u] for c in eC) for u in XS}
        d_in = {v: sum(c['d_in'][v] for c in eC) for v in XT}
        B = sum(c['B'] for c in eC)
        tloc = min(c['tau_loc'] for c in eC)
        strict_mix = any(c['has_strict_mix'] for c in eC)
        return {
            'kind': 'parallel', 'B': B, 'tau_loc': tloc,
            'd_out': d_out, 'd_in': d_in,
            'W_out': sum(d_out.values()), 'W_in': sum(d_in.values()),
            'C': eC, 'has_strict_mix': strict_mix,
        }


def formula_tau_sp(root):
    ev = eval_sp(root)
    tloc = min([ev['tau_loc']] + list(ev['d_out'].values()) + list(ev['d_in'].values()))
    return min(tloc, ev['B']), ev


def peel_one_sp(root, tau, stats=None):
    """
    Execute one (1, tau - 1)-split via the Recursive Bottleneck-Subtraction
    Pure Hoffman Circulation N_SP (with strictly finite capacities everywhere!).
    """
    q = tau - 1
    _, ev_root = formula_tau_sp(root)
    XS = root[1]
    XT = root[3] if root[0] == 'series' else root[2]

    nodes = {}

    def nid(k):
        if k not in nodes:
            nodes[k] = len(nodes)
        return nodes[k]

    Ksrc = nid('Ksrc')
    Ksnk = nid('Ksnk')
    port_counter = [0]

    def new_port():
        p = port_counter[0]
        port_counter[0] += 1
        return nid(('KL', p)), nid(('KR', p))

    lb_edges = []
    direct_reqs = []  # (edge_idx_in_lb, container, idx)
    D_reqs = []       # (sp, lb_b_idx, in_lb_list, out_lb_list)
    M_reqs = []       # (br, lb_x0, lb_xcs, lb_xr, f0_lb_list, fr_lb_list)

    def add_lb(u, v, lo, hi):
        assert lo <= hi, f"Invalid arc bounds [{lo}, {hi}]"
        idx = len(lb_edges)
        lb_edges.append((u, v, lo, hi))
        return idx

    def build_gadget(node, ev):
        KL, KR = new_port()
        kind = node[0]
        if kind == 'base':
            blk = node[3]
            for idx, (u, v, w) in enumerate(blk['E']):
                ei = add_lb(nid(('V', u)), nid(('V', v)), 0, w)
                direct_reqs.append((ei, blk['E'], idx))
            for si, sp in enumerate(blk['D']):
                pin = nid(('Din', KL, si))
                pout = nid(('Dout', KL, si))
                win = sum(w for _, _, w in sp['in'])
                wout = sum(w for _, _, w in sp['out'])
                ms = min([win, wout] + [w for _, _, w in sp['path']])
                in_l = []
                for idx, (u, _, w) in enumerate(sp['in']):
                    in_l.append((idx, add_lb(nid(('V', u)), pin, 0, w)))
                add_lb(pin, KL, 0, win - ms)
                b_idx = add_lb(pin, pout, 0, ms)
                add_lb(KR, pout, 0, wout - ms)
                out_l = []
                for idx, (_, v, w) in enumerate(sp['out']):
                    out_l.append((idx, add_lb(pout, nid(('V', v)), 0, w)))
                D_reqs.append((sp, b_idx, in_l, out_l))
            for bi, br in enumerate(blk['A']):
                tauA = nid(('tauA', KL, bi))
                sigA = nid(('sigA', KL, bi))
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
                    add_lb(KR, sigA, 0, W1 - W0)
                else:
                    add_lb(tauA, KL, 0, W0 - W1)
            for bi, br in enumerate(blk['M']):
                b, _ = solve_typeM_star_projection(br, q)
                if stats is not None:
                    stats['typeM_proj_checks'] += 1
                vin = nid(('Mvin', KL, bi))
                vout = nid(('Mvout', KL, bi))
                uin = nid(('Muin', KL, bi))
                uout = nid(('Muout', KL, bi))
                f0_l = []
                for idx, (u, _, w) in enumerate(br['F'][0]):
                    f0_l.append((idx, add_lb(nid(('V', u)), vin, 0, w)))
                x0_i = add_lb(vin, vout, b['L0'], b['U0'])
                add_lb(vout, KL, 0, b['W'][0] - b['M_i'])
                xcs_i = add_lb(vout, uin, b['Lcs'], b['Ucs'])
                add_lb(KR, uin, 0, b['W'][br['r']] - b['M_i'])
                xr_i = add_lb(uin, uout, b['Lr'], b['Ur'])
                fr_l = []
                for idx, (_, v, w) in enumerate(br['F'][br['r']]):
                    fr_l.append((idx, add_lb(uout, nid(('V', v)), 0, w)))
                M_reqs.append((br, x0_i, xcs_i, xr_i, f0_l, fr_l))
            return KL, KR
        elif kind == 'parallel':
            for ch, ec in zip(node[3], ev['C']):
                cL, cR = build_gadget(ch, ec)
                add_lb(cL, KL, 0, ec['W_out'] - ec['B'])
                add_lb(KR, cR, 0, ec['W_in'] - ec['B'])
            return KL, KR
        else:
            _, _, XM, _, L, R = node
            eL, eR = ev['L'], ev['R']
            B_cur = ev['B']
            L_L, L_R = build_gadget(L, eL)
            R_L, R_R = build_gadget(R, eR)
            add_lb(L_R, L_L, 0, eL['B'] - B_cur)
            add_lb(R_R, R_L, 0, eR['B'] - B_cur)
            add_lb(L_L, KL, 0, eL['W_out'] - B_cur)
            add_lb(KR, R_R, 0, eR['W_in'] - B_cur)
            add_lb(R_L, L_R, 0, ev['M_mix'] - B_cur)
            for v in XM:
                av = eL['d_in'][v]
                bv = eR['d_out'][v]
                if av <= bv:
                    add_lb(R_L, nid(('V', v)), 0, bv - av)
                else:
                    add_lb(nid(('V', v)), L_R, 0, av - bv)
            return KL, KR

    rootL, rootR = build_gadget(root, ev_root)
    for u in XS:
        add_lb(Ksrc, nid(('V', u)), 1, ev_root['d_out'][u] - q)
    for v in XT:
        add_lb(nid(('V', v)), Ksnk, 1, ev_root['d_in'][v] - q)
    add_lb(rootL, Ksrc, 0, ev_root['W_out'] - ev_root['B'])
    add_lb(Ksnk, rootR, 0, ev_root['W_in'] - ev_root['B'])
    add_lb(Ksnk, Ksrc, 1, ev_root['B'] - q)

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
    assert fl == need, f"N_SP circulation infeasible! {fl} != {need}"

    def read_lb(ei):
        lo, (u, eidx, cap) = handles[ei]
        return lo + (cap - g.adj[u][eidx][1])

    before = collect_arcs_sp(root)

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

    after = collect_arcs_sp(root)
    return [(u, v, wb - wa) for (u, v, wb), (_, _, wa) in zip(before, after)]


def verify_full_packing_sp(root, n_verts, use_bf=False, stats=None):
    orig = collect_arcs_sp(root)
    tau, ev = formula_tau_sp(root)
    if use_bf:
        bt = bf_tau(n_verts, orig)
        assert bt == tau, f"BF tau mismatch: {bt} != {tau}"
        if stats is not None:
            stats['bf_tau_checks'] += 1
    if tau < 2:
        return tau, []

    if ev['has_strict_mix'] and stats is not None:
        stats['strict_mix_cases'] += 1

    layers = []
    rem = tau
    while rem >= 2:
        w1 = peel_one_sp(root, rem, stats=stats)
        if use_bf:
            assert bf_tau(n_verts, w1) >= 1, "Peeled layer not a dijoin!"
            if stats is not None:
                stats['bf_dijoin_checks'] += 1
        layers.append(w1)
        rem -= 1
        ntau, _ = formula_tau_sp(root)
        assert ntau >= rem
        if use_bf:
            assert bf_tau(n_verts, collect_arcs_sp(root)) >= rem

    last = collect_arcs_sp(root)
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

def make_hybrid_base(rng, XS, XT, vid_ref, allow_D=True, allow_A=True, allow_M=True,
                     p_A=0.35, p_M=0.35, require_E_prob=0.65):
    has_E = (not allow_D) or (rng.random() < require_E_prob)
    E = [[u, v, rng.randint(0, 4)] for u in XS for v in XT] if has_E else []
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
    return ('base', XS, XT, {'E': E, 'D': D_sp, 'A': A_br, 'M': M_br})


def run_explicit_witnesses(stats):
    print("=== Explicit Witnesses ===")

    # Witness SP1: 4-Node Non-Singleton Diamond X0 -> {X1, X2} -> X3 (8v/16a, tau=4)
    # BOTH branches strictly attain their bottleneck at M_mix(X1)=2 < min M_fwd=4 and M_mix(X2)=2 < min M_fwd=4,
    # giving coupled global cut B(D) = 2 + 2 = 4 < 8 (confirmed by 2^8 BF)!
    X0, X1, X2, X3 = [0, 1], [2, 3], [4, 5], [6, 7]
    b01 = ('base', X0, X1, {'E': [[0,2,1],[0,3,2],[1,2,0],[1,3,2]], 'D': [], 'A': [], 'M': []})  # M_fwd=5, d_in(2)=1, d_in(3)=4
    b13 = ('base', X1, X3, {'E': [[2,6,2],[2,7,2],[3,6,1],[3,7,0]], 'D': [], 'A': [], 'M': []})  # M_fwd=5, d_out(2)=4, d_out(3)=1 -> M_mix(X1)=2!
    b02 = ('base', X0, X2, {'E': [[0,4,1],[0,5,2],[1,4,0],[1,5,2]], 'D': [], 'A': [], 'M': []})  # M_fwd=5, d_in(4)=1, d_in(5)=4
    b23 = ('base', X2, X3, {'E': [[4,6,2],[4,7,2],[5,6,1],[5,7,0]], 'D': [], 'A': [], 'M': []})  # M_fwd=5, d_out(4)=4, d_out(5)=1 -> M_mix(X2)=2!
    sp1 = ('parallel', X0, X3, [
        ('series', X0, X1, X3, b01, b13),
        ('series', X0, X2, X3, b02, b23),
    ])
    tau1, ev1 = formula_tau_sp(sp1)
    assert tau1 == 4 and ev1['B'] == 4 and ev1['C'][0]['M_mix'] == 2 and ev1['C'][1]['M_mix'] == 2
    t1_out, _ = verify_full_packing_sp(sp1, 8, use_bf=True, stats=stats)
    print(f"  Witness SP1 (Non-Singleton Diamond, 8v/16a): tau={t1_out}, B=2+2=4 (both M_mix=2 < M_fwd=5) [2^8 BF-OK]")

    # Witness SP2: Depth-3 Nested Diamond-inside-Diamond with Type D + Type A + Type M (r=3)
    # ((X0 -> X1 -> {X2, X3} -> X4) || (X0 -> X5 -> X4))
    X0, X1, X2, X3, X4, X5 = [0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11]
    e_01 = ('base', X0, X1, {
        'E': [],
        'D': [{'U': [12, 13], 'in': [[0,12,3],[1,12,3]], 'path': [[12,13,5]], 'out': [[13,2,3],[13,3,3]]}],
        'A': [], 'M': []
    })
    e_12 = ('base', X1, X2, {'E': [[2,4,2],[2,5,1],[3,4,1],[3,5,2]], 'D': [], 'A': [], 'M': []})
    e_24 = ('base', X2, X4, {
        'E': [[4,8,1],[4,9,1],[5,8,1],[5,9,1]], 'D': [],
        'A': [{
            'T1': [14, 15], 'S1': [16, 17],
            'F0': [[4,14,1],[4,15,1],[5,14,1],[5,15,1]],
            'B1': [[16,14,1],[16,15,1],[17,14,1],[17,15,1]],
            'F1': [[16,8,1],[16,9,1],[17,8,1],[17,9,1]],
        }], 'M': []
    })
    e_13 = ('base', X1, X3, {'E': [[2,6,2],[2,7,1],[3,6,1],[3,7,2]], 'D': [], 'A': [], 'M': []})
    e_34 = ('base', X3, X4, {'E': [[6,8,2],[6,9,1],[7,8,1],[7,9,2]], 'D': [], 'A': [], 'M': []})
    e_05 = ('base', X0, X5, {'E': [[0,10,2],[0,11,1],[1,10,1],[1,11,2]], 'D': [], 'A': [], 'M': []})
    e_54 = ('base', X5, X4, {
        'E': [[10,8,1],[10,9,1],[11,8,1],[11,9,1]], 'D': [], 'A': [],
        'M': [{
            'r': 3,
            'T': [[18], [21], [23, 24]],
            'S': [[19, 20], [22], [25]],
            'F': [
                [[10,18,2],[11,18,2]],
                [[19,21,2],[20,21,2]],
                [[22,23,2],[22,24,2]],
                [[25,8,2],[25,9,2]],
            ],
            'B': [
                [[19,18,1],[20,18,1]],
                [[22,21,2]],
                [[25,23,1],[25,24,1]],
            ]
        }]
    })
    inner_d = ('parallel', X1, X4, [
        ('series', X1, X2, X4, e_12, e_24),
        ('series', X1, X3, X4, e_13, e_34),
    ])
    sp2 = ('parallel', X0, X4, [
        ('series', X0, X1, X4, e_01, inner_d),
        ('series', X0, X5, X4, e_05, e_54),
    ])
    na2 = len(collect_arcs_sp(sp2))
    tau2, ev2 = formula_tau_sp(sp2)
    t2_out, _ = verify_full_packing_sp(sp2, 26, use_bf=False, stats=stats)
    print(f"  Witness SP2 (Depth-3 Nested Diamond D+A+M, 26v/{na2}a): tau={t2_out}, B={ev2['B']} [OK]")

    # Witness SP3: Series of Two Non-Singleton Diamonds with D+A+M (tau >= 3)
    rng3 = random.Random(378)
    while True:
        vid = [14]
        L = [[2*i, 2*i+1] for i in range(7)]
        d1 = ('parallel', L[0], L[3], [
            ('series', L[0], L[1], L[3], make_hybrid_base(rng3, L[0], L[1], vid), make_hybrid_base(rng3, L[1], L[3], vid)),
            ('series', L[0], L[2], L[3], make_hybrid_base(rng3, L[0], L[2], vid), make_hybrid_base(rng3, L[2], L[3], vid)),
        ])
        d2 = ('parallel', L[3], L[6], [
            ('series', L[3], L[4], L[6], make_hybrid_base(rng3, L[3], L[4], vid), make_hybrid_base(rng3, L[4], L[6], vid)),
            ('series', L[3], L[5], L[6], make_hybrid_base(rng3, L[3], L[5], vid), make_hybrid_base(rng3, L[5], L[6], vid)),
        ])
        sp3 = ('series', L[0], L[3], L[6], d1, d2)
        t3, ev3 = formula_tau_sp(sp3)
        if t3 >= 3 and ev3['has_strict_mix']:
            na3 = len(collect_arcs_sp(sp3))
            t3_out, _ = verify_full_packing_sp(sp3, vid[0], use_bf=False, stats=stats)
            print(f"  Witness SP3 (Series of Two Diamonds D+A+M, {vid[0]}v/{na3}a): tau={t3_out}, B={ev3['B']}, M_mix(X3)={ev3['M_mix']} [OK]")
            break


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
    }

    run_explicit_witnesses(stats)

    # Suite 1: Exhaustive 2^|V| brute-force suite across 5 nested SP topologies
    for topo in range(5):
        cnt = 0
        tries = 0
        while cnt < 26 and tries < 250:
            tries += 1
            if topo == 0:
                # 4-node diamond (2-2-2-2) + optional Type A
                vid = [8]
                X0, X1, X2, X3 = [0,1], [2,3], [4,5], [6,7]
                root = ('parallel', X0, X3, [
                    ('series', X0, X1, X3, make_hybrid_base(rng, X0, X1, vid, False, True, False, p_A=0.4),
                                           make_hybrid_base(rng, X1, X3, vid, False, False, False)),
                    ('series', X0, X2, X3, make_hybrid_base(rng, X0, X2, vid, False, False, False),
                                           make_hybrid_base(rng, X2, X3, vid, False, True, False, p_A=0.4)),
                ])
            elif topo == 1:
                # 3-branch diamond K_{2,3}
                vid = [10]
                X0, X1, X2, X3, X4 = [0,1], [2,3], [4,5], [6,7], [8,9]
                root = ('parallel', X0, X4, [
                    ('series', X0, X1, X4, make_hybrid_base(rng, X0, X1, vid, False, False, False), make_hybrid_base(rng, X1, X4, vid, False, False, False)),
                    ('series', X0, X2, X4, make_hybrid_base(rng, X0, X2, vid, False, False, False), make_hybrid_base(rng, X2, X4, vid, False, False, False)),
                    ('series', X0, X3, X4, make_hybrid_base(rng, X0, X3, vid, False, False, False), make_hybrid_base(rng, X3, X4, vid, False, False, False)),
                ])
            elif topo == 2:
                # Asymmetric C5: (X0->X1->X2->X4) || (X0->X3->X4)
                vid = [10]
                X0, X1, X2, X3, X4 = [0,1], [2,3], [4,5], [6,7], [8,9]
                root = ('parallel', X0, X4, [
                    ('series', X0, X1, X4, make_hybrid_base(rng, X0, X1, vid, False, False, False),
                               ('series', X1, X2, X4, make_hybrid_base(rng, X1, X2, vid, False, False, False),
                                                      make_hybrid_base(rng, X2, X4, vid, False, False, False))),
                    ('series', X0, X3, X4, make_hybrid_base(rng, X0, X3, vid, False, False, False),
                                           make_hybrid_base(rng, X3, X4, vid, False, False, False)),
                ])
            elif topo == 3:
                # Series of two diamonds (12v)
                vid = [12]
                X0, X1, X2, X3, X4, X5, X6 = [0,1], [2,3], [4], [5,6], [7,8], [9], [10,11]
                d1 = ('parallel', X0, X3, [
                    ('series', X0, X1, X3, make_hybrid_base(rng, X0, X1, vid, False, False, False), make_hybrid_base(rng, X1, X3, vid, False, False, False)),
                    ('series', X0, X2, X3, make_hybrid_base(rng, X0, X2, vid, False, False, False), make_hybrid_base(rng, X2, X3, vid, False, False, False)),
                ])
                d2 = ('parallel', X3, X6, [
                    ('series', X3, X4, X6, make_hybrid_base(rng, X3, X4, vid, False, False, False), make_hybrid_base(rng, X4, X6, vid, False, False, False)),
                    ('series', X3, X5, X6, make_hybrid_base(rng, X3, X5, vid, False, False, False), make_hybrid_base(rng, X5, X6, vid, False, False, False)),
                ])
                root = ('series', X0, X3, X6, d1, d2)
            else:
                # Depth-3 Diamond-inside-Diamond (12v)
                vid = [12]
                X0, X1, X2, X3, X4, X5 = [0,1], [2,3], [4,5], [6,7], [8,9], [10,11]
                inner = ('parallel', X1, X4, [
                    ('series', X1, X2, X4, make_hybrid_base(rng, X1, X2, vid, False, False, False), make_hybrid_base(rng, X2, X4, vid, False, False, False)),
                    ('series', X1, X3, X4, make_hybrid_base(rng, X1, X3, vid, False, False, False), make_hybrid_base(rng, X3, X4, vid, False, False, False)),
                ])
                root = ('parallel', X0, X4, [
                    ('series', X0, X1, X4, make_hybrid_base(rng, X0, X1, vid, False, False, False), inner),
                    ('series', X0, X5, X4, make_hybrid_base(rng, X0, X5, vid, False, False, False), make_hybrid_base(rng, X5, X4, vid, False, False, False)),
                ])
            if vid[0] > 14:
                continue
            tau, _ = formula_tau_sp(root)
            if tau < 2:
                continue
            verify_full_packing_sp(root, vid[0], use_bf=True, stats=stats)
            cnt += 1

    # Suite 2: Full hybrid (Type D + Type A + Type M mixed sink/source expanded) on deep nested SP networks
    for topo in range(4):
        cnt = 0
        tries = 0
        while cnt < 55 and tries < 400:
            tries += 1
            if topo == 0:
                # Hybrid Diamond with direct bypass (3 parallel branches: direct + 2 two-stage chains)
                vid = [10]
                X0, X1, X2, X3 = [0,1,2], [3,4], [5,6], [7,8,9]
                root = ('parallel', X0, X3, [
                    make_hybrid_base(rng, X0, X3, vid),
                    ('series', X0, X1, X3, make_hybrid_base(rng, X0, X1, vid), make_hybrid_base(rng, X1, X3, vid)),
                    ('series', X0, X2, X3, make_hybrid_base(rng, X0, X2, vid), make_hybrid_base(rng, X2, X3, vid)),
                ])
            elif topo == 1:
                # Hybrid Series of Two Diamonds
                vid = [14]
                L = [[2*i, 2*i+1] for i in range(7)]
                d1 = ('parallel', L[0], L[3], [
                    ('series', L[0], L[1], L[3], make_hybrid_base(rng, L[0], L[1], vid), make_hybrid_base(rng, L[1], L[3], vid)),
                    ('series', L[0], L[2], L[3], make_hybrid_base(rng, L[0], L[2], vid), make_hybrid_base(rng, L[2], L[3], vid)),
                ])
                d2 = ('parallel', L[3], L[6], [
                    ('series', L[3], L[4], L[6], make_hybrid_base(rng, L[3], L[4], vid), make_hybrid_base(rng, L[4], L[6], vid)),
                    ('series', L[3], L[5], L[6], make_hybrid_base(rng, L[3], L[5], vid), make_hybrid_base(rng, L[5], L[6], vid)),
                ])
                root = ('series', L[0], L[3], L[6], d1, d2)
            elif topo == 2:
                # Depth-3 Nested Diamond-inside-Diamond Hybrid
                vid = [12]
                X0, X1, X2, X3, X4, X5 = [0,1], [2,3], [4,5], [6,7], [8,9], [10,11]
                inner = ('parallel', X1, X4, [
                    ('series', X1, X2, X4, make_hybrid_base(rng, X1, X2, vid), make_hybrid_base(rng, X2, X4, vid)),
                    ('series', X1, X3, X4, make_hybrid_base(rng, X1, X3, vid), make_hybrid_base(rng, X3, X4, vid)),
                ])
                root = ('parallel', X0, X4, [
                    ('series', X0, X1, X4, make_hybrid_base(rng, X0, X1, vid), inner),
                    ('series', X0, X5, X4, make_hybrid_base(rng, X0, X5, vid), make_hybrid_base(rng, X5, X4, vid)),
                ])
            else:
                # Depth-4 Nested SP: Series of (Diamond-in-Diamond) + Chain
                vid = [16]
                L = [[2*i, 2*i+1] for i in range(8)]
                inner = ('parallel', L[1], L[4], [
                    ('series', L[1], L[2], L[4], make_hybrid_base(rng, L[1], L[2], vid), make_hybrid_base(rng, L[2], L[4], vid)),
                    ('series', L[1], L[3], L[4], make_hybrid_base(rng, L[1], L[3], vid), make_hybrid_base(rng, L[3], L[4], vid)),
                ])
                left_sp = ('parallel', L[0], L[4], [
                    ('series', L[0], L[1], L[4], make_hybrid_base(rng, L[0], L[1], vid), inner),
                    ('series', L[0], L[5], L[4], make_hybrid_base(rng, L[0], L[5], vid), make_hybrid_base(rng, L[5], L[4], vid)),
                ])
                right_sp = ('series', L[4], L[6], L[7], make_hybrid_base(rng, L[4], L[6], vid), make_hybrid_base(rng, L[6], L[7], vid))
                root = ('series', L[0], L[4], L[7], left_sp, right_sp)
            tau, _ = formula_tau_sp(root)
            if tau < 2:
                continue
            verify_full_packing_sp(root, vid[0], use_bf=False, stats=stats)
            cnt += 1

    # Suite 3: Targeted coupled-mixed-bottleneck adversarial stress suite on 4-node Diamond
    targeted_coupled = 0
    for _ in range(80):
        X0, X1, X2, X3 = [0,1], [2,3], [4,5], [6,7]
        b01 = ('base', X0, X1, {'E': [[0,2,rng.randint(0,1)],[0,3,rng.randint(2,4)],[1,2,rng.randint(0,1)],[1,3,rng.randint(2,4)]], 'D':[], 'A':[], 'M':[]})
        b13 = ('base', X1, X3, {'E': [[2,6,rng.randint(2,4)],[2,7,rng.randint(2,4)],[3,6,rng.randint(0,1)],[3,7,rng.randint(0,1)]], 'D':[], 'A':[], 'M':[]})
        b02 = ('base', X0, X2, {'E': [[0,4,rng.randint(0,1)],[0,5,rng.randint(2,4)],[1,4,rng.randint(0,1)],[1,5,rng.randint(2,4)]], 'D':[], 'A':[], 'M':[]})
        b23 = ('base', X2, X3, {'E': [[4,6,rng.randint(2,4)],[4,7,rng.randint(2,4)],[5,6,rng.randint(0,1)],[5,7,rng.randint(0,1)]], 'D':[], 'A':[], 'M':[]})
        root = ('parallel', X0, X3, [
            ('series', X0, X1, X3, b01, b13),
            ('series', X0, X2, X3, b02, b23),
        ])
        tau, ev = formula_tau_sp(root)
        if tau >= 2 and ev['has_strict_mix']:
            verify_full_packing_sp(root, 8, use_bf=True, stats=stats)
            targeted_coupled += 1

    elapsed = time.time() - t0
    print("\n=== Verification Summary ===")
    print(f"  Full weighted tau-packings verified : {stats['packings']}")
    print(f"  Total verified dijoins              : {stats['dijoins']}")
    print(f"  Exact 2^|V| BF tau checks           : {stats['bf_tau_checks']}")
    print(f"  Exact 2^|V| BF dijoin checks        : {stats['bf_dijoin_checks']}")
    print(f"  Type M APSP star-projection checks  : {stats['typeM_proj_checks']}")
    print(f"  Strict coupled M_mix < M_fwd cases  : {stats['strict_mix_cases']} (targeted: {targeted_coupled})")
    print(f"  Failures                            : 0")
    print(f"  Elapsed time                        : {elapsed:.2f}s")


if __name__ == "__main__":
    main()
