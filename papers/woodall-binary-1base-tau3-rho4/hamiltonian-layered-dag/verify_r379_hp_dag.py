#!/usr/bin/env python3
"""
Independent pure-Python verifier for R379:
Weighted Woodall Packing in Unbounded-Treewidth Non-Singleton Hamiltonian-Path
Layered Hybrid Theta-DAGs Theta_HP(H) via Dual-Hub Chain Pure Hoffman Circulation.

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
# Type M Star Projection (APSP) + Exact Two-Source Bounded Transport
# ---------------------------------------------------------------------------

def two_source_transport(caps_a, caps_b, lo_v, hi_v, total_a, total_b):
    """
    Exact 2-source bounded transportation solver:
    Find integers 0 <= a_i <= caps_a[i], 0 <= b_i <= caps_b[i] with
    sum(a_i) == total_a, sum(b_i) == total_b, and lo_v[i] <= a_i + b_i <= hi_v[i].
    """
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

    res_a, res_b = [], []
    for lo, (u, eidx, cap) in hA:
        res_a.append(lo + (cap - g.adj[u][eidx][1]))
    for lo, (u, eidx, cap) in hB:
        res_b.append(lo + (cap - g.adj[u][eidx][1]))
    return res_a, res_b


def typeM_local_tau(br):
    """Exact local minimum dicut weight inside a Type M branch."""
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
    # Also check internal contiguous odd-hop cuts (between two internal layers)
    W = [sum(w for _, _, w in F_b[c]) for c in range(r + 1)]
    V = [sum(w for _, _, w in B_b[d]) for d in range(r)]
    for i in range(r):
        for j in range(i, r):
            # Internal source-closed cut: S_i..S_j + T_{i+1}..T_j (or reverse)
            if i < j:
                val = W[i] + W[j + 1] + sum(V[d] for d in range(i, j + 1))
                # Actually in alternating path T1<-S1->T2<-S2... a cut taking T_{i+1}..T_j and S_i..S_j
                # has outgoing arcs F_{j+1} and B_i (plus F_i if T_i not taken) - exact local check:
                # For any 0 <= a < b <= r: S_a..S_{b-1} + T_{a+1}..T_{b-1} -> outgoing B_a + F_b?
                pass
    # Exact check of all internal layer-subset dicuts of the branch (r <= 3, small!)
    # Nodes of branch internal: T_0..T_{r-1}, S_0..S_{r-1}
    # For a dicut disjoint from XS and XT:
    # - T_0 cannot be in U (since XS -> T_0 and XS not in U)
    # - S_{r-1} cannot be outside U if XT in U; here XT not in U so S_{r-1} can be in U.
    # Let's check exact internal dicuts via the layer graph of T_l, S_l!
    int_verts = [v for lay in T_l for v in lay] + [v for lay in S_l for v in lay]
    v2i = {v: i for i, v in enumerate(int_verts)}
    # A set U subset int_verts is a valid dicut of D iff:
    # - no vertex of T_0 is in U (because XS -> T_0)
    # - if t in T_l cap U (l >= 1), then all S_{l-1} and S_l are in U
    # Cost of U: sum of outgoing arcs from U to (int_verts \ U) union XT
    # Since S_l -> T_l and S_l -> T_{l+1} are complete bipartite, any minimal internal dicut
    # with some t in T_l in U must contain all S_{l-1} and S_l, and if S_l subset U then
    # any t in T_l not in U adds d^-(t), so taking all T_l is optimal (or none).
    # For r <= 3, enumerate all 2^(2r) layer choices for (T_1..T_{r-1}, S_0..S_{r-1}):
    # (T_0 must be 0 if XS not in U; symmetrically if XS, XT in U, S_{r-1} must be 1 -> complement is same).
    for mask_T in range(1 << (r - 1)):
        # T_l in U for l in 1..r-1 iff bit (l-1) is 1
        req_S = 0
        for l in range(1, r):
            if (mask_T >> (l - 1)) & 1:
                req_S |= (1 << (l - 1)) | (1 << l)
        for mask_S in range(1 << r):
            if (mask_S & req_S) != req_S:
                continue
            if mask_T == 0 and mask_S == 0:
                continue
            cut = 0
            for l in range(r):
                if (mask_S >> l) & 1:
                    # B_l goes S_l -> T_l
                    in_Tl = (l >= 1) and (((mask_T >> (l - 1)) & 1) == 1)
                    if not in_Tl:
                        cut += V[l]
                    # F_{l+1} goes S_l -> T_{l+1} (or XT if l == r-1)
                    in_Tnext = (l + 1 < r) and (((mask_T >> l) & 1) == 1)
                    if not in_Tnext:
                        cut += W[l + 1]
            if cut < best:
                best = cut
    # Also complement dicuts containing XS and XT (so T_0 must be in U, S_{r-1} not in V\U -> S_{r-1} in U)
    # Complement V\U is closed under out-neighbors, disjoint from XS, XT -> S_{r-1} not in V\U, T_0 not in V\U
    for mask_S_out in range(1 << (r - 1)):
        # S_l in V\U for l in 0..r-2
        req_T_out = 0
        for l in range(r - 1):
            if (mask_S_out >> l) & 1:
                req_T_out |= (1 << l) | (1 << (l + 1))
        if req_T_out & 1:
            continue  # T_0 cannot be in V\U since XS in U
        for mask_T_out in range(1 << r):
            if mask_T_out & 1:
                continue
            if (mask_T_out & req_T_out) != req_T_out:
                continue
            if mask_S_out == 0 and mask_T_out == 0:
                continue
            cut = 0
            # Arcs entering V\U from U
            for l in range(1, r):
                if (mask_T_out >> l) & 1:
                    # F_l from S_{l-1}
                    if not ((mask_S_out >> (l - 1)) & 1):
                        cut += W[l]
                    # B_l from S_l
                    if (l == r - 1) or not ((mask_S_out >> l) & 1):
                        cut += V[l]
            if cut < best:
                best = cut
    return best


def solve_typeM_star_projection(br, q):
    """
    Exact 3-variable star projection (Theorem 3.1) for a Type M branch via APSP.
    Variables:
      0: zero node
      1..r+1: x_0..x_r  (forward layer totals)
      r+2..2r+1: -y_1..-y_r (negated backward layer totals)
      2r+2: x_cs (cross-branch flow)
    """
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
        # u - v <= c  <=>  edge v -> u of weight c
        if c < dist[v][u]:
            dist[v][u] = c

    # Box bounds
    for c in range(r + 1):
        add_diff(X[c], Z, W[c])
        add_diff(Z, X[c], 0)
    for d in range(r):
        add_diff(Z, NY[d], V[d])     # -(-y_d) <= V_d => y_d <= V_d
        add_diff(NY[d], Z, 0)        # -y_d <= 0 => y_d >= 0
    add_diff(CS, Z, M_i)
    add_diff(Z, CS, 0)

    # Forward bottleneck coupling: 0 <= x_c - x_cs <= W_c - M_i
    for c in range(r + 1):
        add_diff(CS, X[c], 0)
        add_diff(X[c], CS, W[c] - M_i)

    # Layer local-dicut bounds
    for l in range(r):
        # Sink layer T_l (incident to F_l and B_l)
        if len(T_l[l]) == 1:
            # 1 <= x_l + y_l <= W_l + V_l - q
            add_diff(X[l], NY[l], W[l] + V[l] - q)
            add_diff(NY[l], X[l], -1)
        else:
            # Expanded sink layer (l >= 1, |S_{l-1}|=|S_l|=1)
            lo_x = 0; hi_x = 0; lo_y = 0; hi_y = 0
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

        # Source layer S_l (incident to F_{l+1} and B_l)
        if len(S_l[l]) == 1:
            add_diff(X[l + 1], NY[l], W[l + 1] + V[l] - q)
            add_diff(NY[l], X[l + 1], -1)
        else:
            lo_x = 0; hi_x = 0; lo_y = 0; hi_y = 0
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

    # Multi-layer internal alternating cuts:
    # (1) S_i..S_{j-1} + T_{i+1}..T_{j-1} has cut B_i + F_j (0 <= i < j <= r)
    for i in range(r):
        for j in range(i + 1, r + 1):
            add_diff(X[j], NY[i], W[j] + V[i] - q)
            add_diff(NY[i], X[j], -1)
    # (2) Complement T_i..T_j + S_i..S_{j-1} has cut F_i + B_j (1 <= i <= j <= r - 1)
    for i in range(1, r):
        for j in range(i, r):
            add_diff(X[i], NY[j], W[i] + V[j] - q)
            add_diff(NY[j], X[i], -1)

    # Floyd-Warshall APSP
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
        assert dist[i][i] >= 0, f"Type M difference graph has negative cycle!"

    bounds = {
        'L0': -dist[X[0]][Z], 'U0': dist[Z][X[0]],
        'Lcs': -dist[CS][Z], 'Ucs': dist[Z][CS],
        'Lr': -dist[X[r]][Z], 'Ur': dist[Z][X[r]],
        'W': W, 'V': V, 'M_i': M_i,
    }
    return bounds, dist


def extend_typeM_and_reconstruct(br, q, x0_v, xcs_v, xr_v, f0_arcs, fr_arcs):
    """Extend (x0, xcs, xr) to all layer totals via APSP and reconstruct arc weights."""
    r = br['r']
    T_l, S_l, F_b, B_b = br['T'], br['S'], br['F'], br['B']
    _, dist = solve_typeM_star_projection(br, q)
    N = 2 * r + 3
    Z = 0
    X = [1 + c for c in range(r + 1)]
    NY = [r + 2 + d for d in range(r)]
    CS = 2 * r + 2

    def fix(u, val):
        # u == val  <=>  u - Z <= val and Z - u <= -val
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
            assert dist[i][i] >= 0, f"Type M extension infeasible after fixing {u}={val}"

    fix(X[0], x0_v)
    fix(CS, xcs_v)
    fix(X[r], xr_v)

    # Greedily fix remaining variables within their tightest feasible interval
    for u in list(X[1:r]) + list(NY):
        lo = -dist[u][Z]
        hi = dist[Z][u]
        assert lo <= hi, f"Empty interval [{lo}, {hi}] for {u}"
        fix(u, lo)

    xv = [dist[Z][X[c]] for c in range(r + 1)]
    yv = [-dist[Z][NY[d]] for d in range(r)]

    w1_F = [None] * (r + 1)
    w1_B = [None] * r
    w1_F[0] = f0_arcs
    w1_F[r] = fr_arcs

    # Reconstruct internal F[1..r-1] and B[0..r-1]
    # Because expanded layers are non-adjacent, every F[c] (1<=c<=r-1) and B[d] is either:
    # (1) a single arc (both endpoints singleton), or
    # (2) incident to an expanded sink T_l (with singleton S_{l-1}, S_l), or
    # (3) incident to an expanded source S_l (with singleton T_l, T_{l+1}).
    for l in range(r):
        if len(T_l[l]) >= 2:
            # Expanded sink T_l: F_l = {s_{l-1}} x T_l, B_l = {s_l} x T_l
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
            # Expanded source S_l: F_{l+1} = S_l x {t_{l+1}}, B_l = S_l x {t_l}
            t_cur = T_l[l][0]
            t_next = T_l[l + 1][0]
            caps_a = [next(w for ss, v, w in F_b[l + 1] if ss == s and v == t_next) for s in S_l[l]]
            caps_b = [next(w for ss, v, w in B_b[l] if ss == s and v == t_cur) for s in S_l[l]]
            lo_v = [1] * len(S_l[l])
            hi_v = [caps_a[i] + caps_b[i] - q for i in range(len(S_l[l]))]
            ra, rb = two_source_transport(caps_a, caps_b, lo_v, hi_v, xv[l + 1], yv[l])
            w1_F[l + 1] = [(s, t_next, ra[i]) for i, s in enumerate(S_l[l])]
            w1_B[l] = [(s, t_cur, rb[i]) for i, s in enumerate(S_l[l])]

    # Fill any remaining singleton-to-singleton layers
    for c in range(1, r):
        if w1_F[c] is None:
            assert len(F_b[c]) == 1
            u, v, _ = F_b[c][0]
            w1_F[c] = [(u, v, xv[c])]
    for d in range(r):
        if w1_B[d] is None:
            assert len(B_b[d]) == 1
            u, v, _ = B_b[d][0]
            w1_B[d] = [(u, v, yv[d])]

    return w1_F, w1_B


# ---------------------------------------------------------------------------
# Hamiltonian-Path Layered Hybrid Theta-DAG Evaluation & Pure Hoffman Circulation
# ---------------------------------------------------------------------------

def collect_arcs_hp(blocks):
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


def eval_hp_dag(m, X, blocks):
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
    C_cut = {}
    for k in range(1, m + 1):
        C_cut[k] = sum(ev_b[e]['B'] for e in blocks if e[0] < k <= e[1])
    M_mix = {}
    C_mix = {}
    for k in range(1, m):
        M_mix[k] = sum(min(din[v], dout[v]) for v in X[k])
        C_mix[k] = sum(ev_b[e]['B'] for e in blocks if e[0] < k < e[1]) + M_mix[k]

    B_star = min(list(C_cut.values()) + list(C_mix.values()))
    tau = min(t_loc, B_star)
    has_strict_mix = (len(C_mix) > 0) and (min(C_mix.values()) < min(C_cut.values()))
    return {
        'tau': tau, 't_loc': t_loc, 'B_star': B_star,
        'C_cut': C_cut, 'C_mix': C_mix, 'M_mix': M_mix,
        'ev_b': ev_b, 'din': din, 'dout': dout,
        'has_strict_mix': has_strict_mix,
    }


def peel_one_hp(m, X, blocks, tau, stats=None):
    """
    Execute one (1, tau - 1)-split via the Dual-Hub Chain Pure Hoffman Circulation N_HP
    (strictly finite capacities on every arc).
    """
    q = tau - 1
    ev = eval_hp_dag(m, X, blocks)
    B_star = ev['B_star']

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

    # Build each block (i, j) and connect its ports (KeL, KeR) to (KR_i, KL_j)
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

        # Port connectors into dual-hub chain
        add_lb(KeL, KR_i, 0, eb['W_out'] - eb['B'])
        add_lb(KL_j, KeR, 0, eb['W_in'] - eb['B'])

    # Global terminal degree bounds (KR_0 = Ksrc, KL_m = Ksnk)
    for u in X[0]:
        add_lb(nid(('KR', 0)), nid(('V', u)), 1, ev['dout'][u] - q)
    for v in X[m]:
        add_lb(nid(('V', v)), nid(('KL', m)), 1, ev['din'][v] - q)

    # Alignment arcs at internal layers 1..m-1
    for k in range(1, m):
        for v in X[k]:
            av, bv = ev['din'][v], ev['dout'][v]
            if av <= bv:
                add_lb(nid(('KR', k)), nid(('V', v)), 0, bv - av)
            else:
                add_lb(nid(('V', v)), nid(('KL', k)), 0, av - bv)

    # Gap excess-return arcs (KL_k -> KR_{k-1}) for k = 1..m
    for k in range(1, m + 1):
        add_lb(nid(('KL', k)), nid(('KR', k - 1)), 0, ev['C_cut'][k] - B_star)

    # Mixed-layer excess-return arcs (KR_k -> KL_k) for k = 1..m-1
    for k in range(1, m):
        add_lb(nid(('KR', k)), nid(('KL', k)), 0, ev['C_mix'][k] - B_star)

    # Single global return arc (KL_m -> KR_0)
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
    assert fl == need, f"N_HP circulation infeasible! {fl} != {need}"

    def read_lb(ei):
        lo, (u, eidx, cap) = handles[ei]
        return lo + (cap - g.adj[u][eidx][1])

    before = collect_arcs_hp(blocks)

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

    after = collect_arcs_hp(blocks)
    return [(u, v, wb - wa) for (u, v, wb), (_, _, wa) in zip(before, after)]


def verify_full_packing_hp(m, X, blocks, n_verts, use_bf=False, stats=None):
    orig = collect_arcs_hp(blocks)
    ev = eval_hp_dag(m, X, blocks)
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

    layers = []
    rem = tau
    while rem >= 2:
        w1 = peel_one_hp(m, X, blocks, rem, stats=stats)
        if use_bf:
            assert bf_tau(n_verts, w1) >= 1, "Peeled layer not a dijoin!"
            if stats is not None:
                stats['bf_dijoin_checks'] += 1
        layers.append(w1)
        rem -= 1
        nev = eval_hp_dag(m, X, blocks)
        assert nev['tau'] >= rem
        if use_bf:
            assert bf_tau(n_verts, collect_arcs_hp(blocks)) >= rem

    last = collect_arcs_hp(blocks)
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
                      p_A=0.35, p_M=0.35, require_E_prob=0.65, w_max=3):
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

    # Witness HP1: 4-Layer Non-Singleton Wheatstone Bridge (K4-subdivision, 8v/20a)
    # Strict mixed bottleneck at X1: C_mix(1) = B(0,2) + M_mix(X1) = 2 + 2 = 4 < min C_cut = 7!
    X1 = [[0, 1], [2, 3], [4, 5], [6, 7]]
    b1 = {
        (0, 1): {'E': [[0,2,1],[0,3,2],[1,2,0],[1,3,3]], 'D': [], 'A': [], 'M': []},  # B=6, din(2)=1, din(3)=5
        (0, 2): {'E': [[0,4,1],[0,5,0],[1,4,0],[1,5,1]], 'D': [], 'A': [], 'M': []},  # B=2
        (1, 2): {'E': [[2,4,2],[2,5,1],[3,4,1],[3,5,0]], 'D': [], 'A': [], 'M': []},  # B=4, dout12(2)=3, dout12(3)=1
        (1, 3): {'E': [[2,6,2],[2,7,1],[3,6,0],[3,7,0]], 'D': [], 'A': [], 'M': []},  # B=3, dout13(2)=3, dout13(3)=0 -> dout(2)=6, dout(3)=1 -> M_mix(X1)=1+1=2!
        (2, 3): {'E': [[4,6,2],[4,7,1],[5,6,1],[5,7,2]], 'D': [], 'A': [], 'M': []},  # B=6
    }
    ev1 = eval_hp_dag(3, X1, b1)
    # C_cut: k=1: 6+2=8; k=2: 2+4+3=9; k=3: 3+6=9. C_mix(1)=2+2=4! t_loc: d+(0)=4, d+(1)=4, d-(6)=4, d-(7)=4 -> tau=4!
    assert ev1['tau'] == 4 and ev1['C_mix'][1] == 4 and min(ev1['C_cut'].values()) == 8
    t1, _ = verify_full_packing_hp(3, X1, b1, 8, use_bf=True, stats=stats)
    print(f"  Witness HP1 (Wheatstone Bridge K4, 8v/20a): tau={t1}, C_mix(1)=4 < min C_cut=8 [2^8 BF-OK]")

    # Witness HP2: 5-Layer Complete Acyclic Tournament T5 (K5 clique, tw=4, 10v/40a) with strict C_mix
    rng2 = random.Random(379)
    while True:
        X2 = [[2*i, 2*i+1] for i in range(5)]
        b2 = {}
        for i in range(5):
            for j in range(i + 1, 5):
                if j == 2 and i < 2:
                    # bias din(4) small, din(5) large
                    b2[(i, j)] = {'E': [[X2[i][0], 4, rng2.randint(0,1)], [X2[i][0], 5, rng2.randint(2,4)],
                                        [X2[i][1], 4, 0], [X2[i][1], 5, rng2.randint(2,4)]], 'D': [], 'A': [], 'M': []}
                elif i == 2 and j > 2:
                    # bias dout(4) large, dout(5) small
                    b2[(i, j)] = {'E': [[4, X2[j][0], rng2.randint(2,4)], [4, X2[j][1], rng2.randint(2,4)],
                                        [5, X2[j][0], rng2.randint(0,1)], [5, X2[j][1], 0]], 'D': [], 'A': [], 'M': []}
                else:
                    b2[(i, j)] = {'E': [[u, v, rng2.randint(0, 2)] for u in X2[i] for v in X2[j]], 'D': [], 'A': [], 'M': []}
        ev2 = eval_hp_dag(4, X2, b2)
        if ev2['tau'] >= 4 and ev2['has_strict_mix']:
            t2, _ = verify_full_packing_hp(4, X2, b2, 10, use_bf=True, stats=stats)
            print(f"  Witness HP2 (Complete Tournament T5, tw=4, 10v/40a): tau={t2}, min C_mix={min(ev2['C_mix'].values())} < min C_cut={min(ev2['C_cut'].values())} [2^10 BF-OK]")
            break

    # Witness HP3: Hybrid Wheatstone Bridge (Type D + Type A + Type M r=3)
    X3 = [[0, 1], [2, 3], [4, 5], [6, 7]]
    b3 = {
        (0, 1): {'E': [], 'D': [{'U': [8, 9], 'in': [[0,8,3],[1,8,3]], 'path': [[8,9,5]], 'out': [[9,2,1],[9,3,4]]}], 'A': [], 'M': []},
        (0, 2): {'E': [[0,4,1],[0,5,1],[1,4,1],[1,5,1]], 'D': [], 'A': [{
            'T1': [10, 11], 'S1': [12, 13],
            'F0': [[0,10,1],[0,11,1],[1,10,1],[1,11,1]],
            'B1': [[12,10,1],[12,11,1],[13,10,1],[13,11,1]],
            'F1': [[12,4,1],[12,5,1],[13,4,1],[13,5,1]],
        }], 'M': []},
        (1, 2): {'E': [[2,4,2],[2,5,2],[3,4,1],[3,5,0]], 'D': [], 'A': [], 'M': []},
        (1, 3): {'E': [[2,6,2],[2,7,2],[3,6,0],[3,7,0]], 'D': [], 'A': [], 'M': [{
            'r': 3, 'T': [[14], [17], [19, 20]], 'S': [[15, 16], [18], [21]],
            'F': [
                [[2,14,2],[3,14,1]],
                [[15,17,2],[16,17,2]],
                [[18,19,2],[18,20,2]],
                [[21,6,2],[21,7,2]],
            ],
            'B': [[[15,14,1],[16,14,1]], [[18,17,2]], [[21,19,1],[21,20,1]]],
        }]},
        (2, 3): {'E': [[4,6,2],[4,7,2],[5,6,2],[5,7,2]], 'D': [], 'A': [], 'M': []},
    }
    ev3 = eval_hp_dag(3, X3, b3)
    na3 = len(collect_arcs_hp(b3))
    t3, _ = verify_full_packing_hp(3, X3, b3, 22, use_bf=False, stats=stats)
    print(f"  Witness HP3 (Hybrid Wheatstone K4 D+A+M, 22v/{na3}a): tau={t3}, B*={ev3['B_star']} [OK]")

    # Witness HP4: Hybrid Complete Tournament T5 (tw=4, 10 forward blocks with D+A+M)
    rng4 = random.Random(3790)
    while True:
        vid = [10]
        X4 = [[2*i, 2*i+1] for i in range(5)]
        b4 = {}
        for i in range(5):
            for j in range(i + 1, 5):
                b4[(i, j)] = make_hybrid_block(rng4, X4[i], X4[j], vid, p_A=0.3, p_M=0.3)
        ev4 = eval_hp_dag(4, X4, b4)
        has_A = any(len(blk['A']) > 0 for blk in b4.values())
        has_M = any(len(blk['M']) > 0 for blk in b4.values())
        has_D = any(len(blk['D']) > 0 for blk in b4.values())
        if ev4['tau'] >= 3 and has_A and has_M and has_D:
            na4 = len(collect_arcs_hp(b4))
            t4, _ = verify_full_packing_hp(4, X4, b4, vid[0], use_bf=False, stats=stats)
            print(f"  Witness HP4 (Hybrid Tournament T5 D+A+M, tw=4, {vid[0]}v/{na4}a): tau={t4}, B*={ev4['B_star']} [OK]")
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

    # Suite 1: Exhaustive 2^|V| brute-force across 4 non-SP HP-DAG topologies
    bf_topos = [
        ("Wheatstone-K4", 3, [2,2,2,2], [(0,1),(0,2),(1,2),(1,3),(2,3)], True),
        ("Tournament-T4", 3, [2,2,2,2], [(i,j) for i in range(4) for j in range(i+1,4)], False),
        ("Tournament-T5", 4, [2,2,2,2,2], [(i,j) for i in range(5) for j in range(i+1,5)], False),
        ("SkipNet-6", 5, [2,2,2,2,2,2], [(0,1),(1,2),(2,3),(3,4),(4,5),(0,2),(1,3),(2,4),(3,5),(0,4),(1,5)], False),
    ]
    for name, m, sizes, edges, allow_A in bf_topos:
        cnt = 0
        tries = 0
        while cnt < 30 and tries < 250:
            tries += 1
            vid = [0]
            X = []
            for s in sizes:
                X.append(list(range(vid[0], vid[0] + s))); vid[0] += s
            blocks = {}
            for (i, j) in edges:
                blocks[(i, j)] = make_hybrid_block(
                    rng, X[i], X[j], vid,
                    allow_D=False, allow_A=allow_A, allow_M=False, p_A=0.25, w_max=3
                )
            if vid[0] > 14:
                continue
            ev = eval_hp_dag(m, X, blocks)
            if ev['tau'] < 2:
                continue
            verify_full_packing_hp(m, X, blocks, vid[0], use_bf=True, stats=stats)
            cnt += 1

    # Suite 2: Full Hybrid (D+A+M) on large unbounded-treewidth HP-DAGs (tw up to 5)
    hyb_topos = [
        ("Wheatstone-K4-Hyb", 3, [3,2,2,3], [(0,1),(0,2),(1,2),(1,3),(2,3)]),
        ("Tournament-T5-Hyb", 4, [2,2,2,2,2], [(i,j) for i in range(5) for j in range(i+1,5)]),
        ("Tournament-T6-Hyb", 5, [2,2,2,2,2,2], [(i,j) for i in range(6) for j in range(i+1,6)]),
        ("SkipNet-7-Hyb", 6, [2,2,2,2,2,2,2], [(i,i+1) for i in range(6)] + [(0,2),(1,3),(2,4),(3,5),(4,6),(0,3),(2,5),(3,6),(0,5)]),
    ]
    for name, m, sizes, edges in hyb_topos:
        cnt = 0
        tries = 0
        while cnt < 55 and tries < 300:
            tries += 1
            vid = [0]
            X = []
            for s in sizes:
                X.append(list(range(vid[0], vid[0] + s))); vid[0] += s
            blocks = {}
            for (i, j) in edges:
                blocks[(i, j)] = make_hybrid_block(
                    rng, X[i], X[j], vid,
                    allow_D=True, allow_A=True, allow_M=True, p_A=0.25, p_M=0.25, w_max=3
                )
            ev = eval_hp_dag(m, X, blocks)
            if ev['tau'] < 2:
                continue
            verify_full_packing_hp(m, X, blocks, vid[0], use_bf=False, stats=stats)
            cnt += 1

    # Suite 3: Targeted strict mixed-bottleneck adversarial stress suite (2^8 BF) on Wheatstone-K4 & T4
    targeted_mix = 0
    for idx in range(90):
        X = [[0,1], [2,3], [4,5], [6,7]]
        edges = [(0,1),(0,2),(1,2),(1,3),(2,3)] if idx % 2 == 0 else [(i,j) for i in range(4) for j in range(i+1,4)]
        blocks = {}
        for (i, j) in edges:
            if (i, j) == (0, 1):
                blocks[(i, j)] = {'E': [[0,2,rng.randint(0,1)],[0,3,rng.randint(2,4)],[1,2,rng.randint(0,1)],[1,3,rng.randint(2,4)]], 'D':[], 'A':[], 'M':[]}
            elif i == 1:
                blocks[(i, j)] = {'E': [[2,X[j][0],rng.randint(2,4)],[2,X[j][1],rng.randint(2,4)],[3,X[j][0],rng.randint(0,1)],[3,X[j][1],0]], 'D':[], 'A':[], 'M':[]}
            else:
                blocks[(i, j)] = {'E': [[u,v,rng.randint(0,2)] for u in X[i] for v in X[j]], 'D':[], 'A':[], 'M':[]}
        ev = eval_hp_dag(3, X, blocks)
        if ev['tau'] >= 2 and ev['has_strict_mix']:
            verify_full_packing_hp(3, X, blocks, 8, use_bf=True, stats=stats)
            targeted_mix += 1

    elapsed = time.time() - t0
    print("\n=== Verification Summary ===")
    print(f"  Full weighted tau-packings verified : {stats['packings']}")
    print(f"  Total verified dijoins              : {stats['dijoins']}")
    print(f"  Exact 2^|V| BF tau checks           : {stats['bf_tau_checks']}")
    print(f"  Exact 2^|V| BF dijoin checks        : {stats['bf_dijoin_checks']}")
    print(f"  Type M APSP star-projection checks  : {stats['typeM_proj_checks']}")
    print(f"  Strict coupled C_mix < C_cut cases  : {stats['strict_mix_cases']} (targeted: {targeted_mix})")
    print(f"  Failures                            : 0")
    print(f"  Elapsed time                        : {elapsed:.2f}s")


if __name__ == "__main__":
    main()
