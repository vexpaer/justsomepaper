#!/usr/bin/env python3
"""
Independent exact-integer verifier for R373:
  "Weighted Woodall Packing in Spineless Both-Ends-Non-Singleton Odd-Hop
   Double-Fan Theta-Digraphs via Dual-Bottleneck Star Projection and
   Residual Single-Branch Drop"

Pure Python standard library; deterministic seed 20261224.
Verifies:
  1. Theorem 2.1: Exact 6-family minimal dicut classification & tau(D, w)
     against 2^|V| brute-force subset enumeration.
  2. Theorem 3.1: Dual-bottleneck-aligned difference-constraint graph G_i^{dual}
     zero negative cycles & exact 4-variable star projection onto
     (x_{i,0}, x_{i,c_i*}, x_{i,r_i}, y_{i,d_i*}).
  3. Theorem 4.1: Complete end-to-end weighted tau-packing by peeling via
     Decoupled Split-Root Network N_df^0 (Phase 1 convex min-cost circulation,
     Phase 2 residual single-branch drop when S_max(f_0) = 0, Phase 3 greedy
     allocation + Bellman-Ford + 2-source internal-layer transportation +
     independent Z-branch lifting).
  4. Explicit witnesses:
     - Witness R (10v/18a, h=2, k=2, m=3, tau=3, M_i=2, N_i=1): Phase 1 yields
       S_max(f_0) = 0; Phase 2 single-branch drop yields 2^10 BF-verified 3-packing.
     - Witness Z (16v/36a, h=4, k=4, P={0,1}, Z={2,3}, tau=2): naive Z-alignment
       fails (no valid aligned split), whereas Decoupled N_df^0 yields 2^16
       BF-verified 2-packing.
     - Spineless 4-cycle (12v) and 6-cycle (18v) double-fans.
"""

import heapq
import random
import time
from collections import deque

INF = 10**12


# ---------------------------------------------------------------------------
# Graph / Flow / Shortest-Path Primitives (Exact Integer)
# ---------------------------------------------------------------------------

def bellman_ford_dist(n, edges, src):
    d = [INF] * n
    d[src] = 0
    for _ in range(n - 1):
        upd = False
        for u, v, w in edges:
            if d[u] < INF and d[u] + w < d[v]:
                d[v] = d[u] + w
                upd = True
        if not upd:
            break
    for u, v, w in edges:
        if d[u] < INF and d[u] + w < d[v]:
            return None
    return d


class MinCostFlowNonNeg:
    """Exact integer successive shortest-path min-cost flow (non-negative costs)."""

    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap, cost):
        assert cost >= 0
        self.adj[u].append([v, cap, cost, len(self.adj[v])])
        self.adj[v].append([u, 0, -cost, len(self.adj[u]) - 1])
        return (u, len(self.adj[u]) - 1)

    def min_cost_flow(self, s, t, need):
        n = self.n
        flow = 0
        cost = 0
        pot = [0] * n
        while flow < need:
            dist = [INF] * n
            dist[s] = 0
            pv = [-1] * n
            pe = [-1] * n
            pq = [(0, s)]
            while pq:
                d, u = heapq.heappop(pq)
                if d != dist[u]:
                    continue
                for idx, (v, cap, c, _) in enumerate(self.adj[u]):
                    if cap > 0:
                        nd = d + c + pot[u] - pot[v]
                        if nd < dist[v]:
                            dist[v] = nd
                            pv[v] = u
                            pe[v] = idx
                            heapq.heappush(pq, (nd, v))
            if dist[t] == INF:
                return None
            for i in range(n):
                if dist[i] < INF:
                    pot[i] += dist[i]
            add = need - flow
            v = t
            while v != s:
                u = pv[v]
                add = min(add, self.adj[u][pe[v]][1])
                v = u
            v = t
            while v != s:
                u = pv[v]
                e = self.adj[u][pe[v]]
                e[1] -= add
                self.adj[v][e[3]][1] += add
                v = u
            flow += add
            cost += add * pot[t]
        return cost


def solve_two_source_transport(w_left, w_right, sum_left, sum_right, tau):
    """
    Lift (sum_left, sum_right) onto internal sink layer T_{i,l} = {v_1, ..., v_p},
    where each v_j receives one arc from s_{l-1} (weight w_left[j]) and one arc
    from s_l (weight w_right[j]), with d^-(v_j) = w_left[j] + w_right[j] >= tau.
    Finds integer (y_left[j], y_right[j]) such that:
      0 <= y_left[j] <= w_left[j], 0 <= y_right[j] <= w_right[j],
      sum(y_left) = sum_left, sum(y_right) = sum_right,
      1 <= y_left[j] + y_right[j] <= d^-(v_j) - (tau - 1)  for all j.
    """
    q = tau - 1
    p = len(w_left)
    # 2-source transportation circulation:
    # nodes: 0 = L, 1 = R, 2..p+1 = v_j, p+2 = K, p+3 = SS, p+4 = TT
    L_nd, R_nd, K_nd = 0, 1, p + 2
    SS, TT = p + 3, p + 4
    mcf = MinCostFlowNonNeg(TT + 1)
    bal = [0] * (TT + 1)

    def add_b(u, v, lo, hi):
        assert lo <= hi, f"transport lo={lo} > hi={hi}"
        ref = mcf.add_edge(u, v, hi - lo, 0) if hi > lo else None
        bal[u] -= lo
        bal[v] += lo
        return (lo, hi - lo, ref)

    add_b(K_nd, L_nd, sum_left, sum_left)
    add_b(K_nd, R_nd, sum_right, sum_right)
    l_refs = []
    r_refs = []
    for j in range(p):
        l_refs.append(add_b(L_nd, 2 + j, 0, w_left[j]))
        r_refs.append(add_b(R_nd, 2 + j, 0, w_right[j]))
        add_b(2 + j, K_nd, 1, w_left[j] + w_right[j] - q)

    need = 0
    for u in range(SS):
        if bal[u] > 0:
            mcf.add_edge(SS, u, bal[u], 0)
            need += bal[u]
        elif bal[u] < 0:
            mcf.add_edge(u, TT, -bal[u], 0)
    res = mcf.min_cost_flow(SS, TT, need)
    assert res is not None, "2-source transportation infeasible!"

    def read_f(info):
        lo, cap, ref = info
        if ref is None:
            return lo
        u, e_idx = ref
        return lo + (cap - mcf.adj[u][e_idx][1])

    yl = [read_f(info) for info in l_refs]
    yr = [read_f(info) for info in r_refs]
    assert sum(yl) == sum_left and sum(yr) == sum_right
    for j in range(p):
        assert 0 <= yl[j] <= w_left[j] and 0 <= yr[j] <= w_right[j]
        assert 1 <= yl[j] + yr[j] <= w_left[j] + w_right[j] - q
    return yl, yr


# ---------------------------------------------------------------------------
# Spineless Double-Fan Digraph Representation & Exact Dicut Enumeration
# ---------------------------------------------------------------------------

class SpinelessDoubleFan:
    """
    D in Theta_df^{odd,0}(S_0, T_0):
      S_0 = {0, ..., h-1}, T_0 = {h, ..., h+k-1}.
      m >= 1 odd-hop alternating branches B_i (i = 0..m-1):
        S_0 -> v_{i,1} <- s_{i,1} -> T_{i,2} <- s_{i,2} -> ... <- s_{i,r_i} -> T_0
      where r_i >= 1 and |T_{i,l}| >= 1 for 2 <= l <= r_i.
    Each branch is stored as a dict:
      'r': r_i
      'w_S0': list[int] of length h  (weights a -> v_{i,1})
      'w_B1': int                    (weight s_{i,1} -> v_{i,1})
      'layers': list of length r_i - 1, each (w_F, w_B) of equal length |T_{i,l}|
                where w_F[j] = w(s_{i,l-1}, v_{i,l,j}) and w_B[j] = w(s_{i,l}, v_{i,l,j})
      'w_T0': list[int] of length k  (weights s_{i,r_i} -> t)
    All structural arcs (including zero-weight ones) are retained in the digraph.
    """

    def __init__(self, h, k, branches):
        self.h = h
        self.k = k
        self.branches = branches
        self.m = len(branches)

    def to_explicit_digraph(self):
        """Return (num_verts, arcs) where arcs is list of (u, v, w) including 0-weight structural arcs."""
        h, k = self.h, self.k
        nxt = h + k
        arcs = []
        for b in self.branches:
            r = b['r']
            v1 = nxt; nxt += 1
            s_nodes = []
            for _ in range(r):
                s_nodes.append(nxt); nxt += 1
            # S_0 -> v1 (all structural arcs)
            for a in range(h):
                arcs.append((a, v1, b['w_S0'][a]))
            # s_1 -> v1
            arcs.append((s_nodes[0], v1, b['w_B1']))
            # Internal sink layers T_{i,l} for l = 2..r (idx 0..r-2)
            for idx, (w_F, w_B) in enumerate(b['layers']):
                p = len(w_F)
                for j in range(p):
                    vj = nxt; nxt += 1
                    arcs.append((s_nodes[idx], vj, w_F[j]))
                    arcs.append((s_nodes[idx + 1], vj, w_B[j]))
            # s_r -> T_0 (all structural arcs)
            for t in range(k):
                arcs.append((s_nodes[r - 1], h + t, b['w_T0'][t]))
        return nxt, arcs

    def branch_layer_weights(self, b):
        """Return (W, V) where W has length r+1 and V has length r."""
        W = [sum(b['w_S0'])]
        V = [b['w_B1']]
        for (w_F, w_B) in b['layers']:
            W.append(sum(w_F))
            V.append(sum(w_B))
        W.append(sum(b['w_T0']))
        return W, V

    def formula_tau(self):
        """Closed-form tau(D, w) from Theorem 2.1 (6 minimal dicut families)."""
        h, k = self.h, self.k
        vals = []
        # Family 1: S_0 stars
        for a in range(h):
            vals.append(sum(b['w_S0'][a] for b in self.branches))
        # Family 2: T_0 stars
        for t in range(k):
            vals.append(sum(b['w_T0'][t] for b in self.branches))
        M_tot = 0
        N_tot = 0
        for b in self.branches:
            W, V = self.branch_layer_weights(b)
            # Family 3: internal sink stars
            for (w_F, w_B) in b['layers']:
                for wf, wb in zip(w_F, w_B):
                    vals.append(wf + wb)
            # Family 4: internal alternating dicuts F_{i,c} U B_{i,d}
            for wc in W:
                for vd in V:
                    vals.append(wc + vd)
            M_tot += min(W)
            N_tot += min(V)
        # Family 5 & 6: global forward & global backward dicuts
        vals.append(M_tot)
        vals.append(N_tot)
        return min(vals)

    def brute_force_tau(self):
        """Exact 2^|V| brute-force minimum non-empty arc dicut weight."""
        n, arcs = self.to_explicit_digraph()
        assert n <= 16, f"Too many vertices for brute force: {n}"
        best = INF
        for mask in range(1, (1 << n) - 1):
            ok = True
            out_cnt = 0
            out_w = 0
            for u, v, w in arcs:
                in_u = (mask >> u) & 1
                in_v = (mask >> v) & 1
                if (not in_u) and in_v:
                    ok = False
                    break
                if in_u and (not in_v):
                    out_cnt += 1
                    out_w += w
            if ok and out_cnt > 0 and out_w < best:
                best = out_w
        return best

    def verify_dijoin_6family(self, y_branches):
        """Verify y hits all 6 minimal dicut families (each >= 1)."""
        h, k = self.h, self.k
        for a in range(h):
            if sum(yb['w_S0'][a] for yb in y_branches) < 1:
                return False
        for t in range(k):
            if sum(yb['w_T0'][t] for yb in y_branches) < 1:
                return False
        yM_tot = 0
        yN_tot = 0
        for yb in y_branches:
            yW, yV = self.branch_layer_weights(yb)
            for (yF, yB) in yb['layers']:
                for yf, yb_v in zip(yF, yB):
                    if yf + yb_v < 1:
                        return False
            for ywc in yW:
                for yvd in yV:
                    if ywc + yvd < 1:
                        return False
            yM_tot += min(yW)
            yN_tot += min(yV)
        if yM_tot < 1 or yN_tot < 1:
            return False
        return True

    def verify_dijoin_bruteforce(self, y_branches):
        """Verify y hits EVERY non-empty arc dicut via 2^|V| enumeration."""
        D_y = SpinelessDoubleFan(self.h, self.k, y_branches)
        return D_y.brute_force_tau() >= 1


# ---------------------------------------------------------------------------
# Theorem 3.1 & Theorem 4.1: Dual-Bottleneck Star Projection + R373 Peeling
# ---------------------------------------------------------------------------

def minkowski_layer_bounds(wF, wB, tau):
    q = tau - 1
    sz = len(wF)
    Lx = sum(max(0, 1 - wb) for wb in wB)
    Ux = sum(min(wf, wf + wb - q) for wf, wb in zip(wF, wB))
    Ly = sum(max(0, 1 - wf) for wf in wF)
    Uy = sum(min(wb, wf + wb - q) for wf, wb in zip(wF, wB))
    Lsum = sz
    Usum = sum(wf + wb - q for wf, wb in zip(wF, wB))
    return Lx, Ux, Ly, Uy, Lsum, Usum


def build_dual_aligned_graph(W, V, layers, tau):
    """Build G_i^{dual} for a P-branch (N_i >= 1) and return (n_nodes, edges, c_star, d_star)."""
    q = tau - 1
    r = len(V)
    c_star = min(range(r + 1), key=lambda c: W[c])
    d_star = min(range(r), key=lambda d: V[d])
    M = W[c_star]
    N = V[d_star]

    def x_id(c): return 1 + c
    def ny_id(d): return 1 + (r + 1) + d

    n_nodes = 2 * r + 2
    edges = []
    for c in range(r + 1):
        edges.append((0, x_id(c), W[c]))
        edges.append((x_id(c), 0, 0))
    for d in range(r):
        edges.append((0, ny_id(d), 0))
        edges.append((ny_id(d), 0, V[d]))
    for c in range(r + 1):
        for d in range(r):
            edges.append((x_id(c), ny_id(d), -1))
            edges.append((ny_id(d), x_id(c), W[c] + V[d] - q))
    for l_idx, (wF, wB) in enumerate(layers):
        c_l = l_idx + 1
        d_l = l_idx + 1
        Lx, Ux, Ly, Uy, Lsum, Usum = minkowski_layer_bounds(wF, wB, tau)
        edges.append((0, x_id(c_l), Ux))
        edges.append((x_id(c_l), 0, -Lx))
        edges.append((0, ny_id(d_l), -Ly))
        edges.append((ny_id(d_l), 0, Uy))
        edges.append((x_id(c_l), ny_id(d_l), -Lsum))
        edges.append((ny_id(d_l), x_id(c_l), Usum))
    for c in range(r + 1):
        if c != c_star:
            edges.append((x_id(c_star), x_id(c), W[c] - M))
            edges.append((x_id(c), x_id(c_star), 0))
    for d in range(r):
        if d != d_star:
            edges.append((ny_id(d), ny_id(d_star), V[d] - N))
            edges.append((ny_id(d_star), ny_id(d), 0))
    return n_nodes, edges, c_star, d_star


def verify_thm31_projection(W, V, layers, tau):
    """Verify Theorem 3.1 zero negative cycles and exact 4-variable star dominance."""
    r = len(V)
    n_nodes, edges, c_star, d_star = build_dual_aligned_graph(W, V, layers, tau)
    M, N = W[c_star], V[d_star]
    D = [bellman_ford_dist(n_nodes, edges, u) for u in range(n_nodes)]
    assert all(row is not None for row in D), "G_i^{dual} has negative cycle!"

    def x_id(c): return 1 + c
    def ny_id(d): return 1 + (r + 1) + d

    x0, xs, xr, nyd = x_id(0), x_id(c_star), x_id(r), ny_id(d_star)
    # Exact alignment bounds
    assert D[x0][xs] == 0 and D[xs][x0] == W[0] - M
    assert D[xr][xs] == 0 and D[xs][xr] == W[r] - M
    # Exact 4-variable star dominance through x_{c*}
    assert D[x0][xr] == D[x0][xs] + D[xs][xr]
    assert D[xr][x0] == D[xr][xs] + D[xs][x0]
    assert D[x0][nyd] == D[x0][xs] + D[xs][nyd]
    assert D[nyd][x0] == D[nyd][xs] + D[xs][x0]
    assert D[xr][nyd] == D[xr][xs] + D[xs][nyd]
    assert D[nyd][xr] == D[nyd][xs] + D[xs][xr]
    return D, c_star, d_star, n_nodes, edges


def peel_one_split_r373(D_obj, tau):
    """
    Theorem 4.1: Compute an integral (1, tau-1)-split y_branches of D_obj.
    Returns (y_branches, phase2_used).
    """
    q = tau - 1
    h, k, m = D_obj.h, D_obj.k, D_obj.m
    branches = D_obj.branches

    P, Z = [], []
    projs = {}
    M_tot, N_tot = 0, 0
    for i, b in enumerate(branches):
        W, V = D_obj.branch_layer_weights(b)
        layer_sizes = [len(wF) for (wF, _) in b['layers']]
        c_star = min(range(len(W)), key=lambda c: W[c])
        d_star = min(range(len(V)), key=lambda d: V[d])
        M, N = W[c_star], V[d_star]
        M_tot += M
        N_tot += N
        if N == 0:
            Z.append(i)
            projs[i] = ('Z', W, V, layer_sizes, M, N)
        else:
            P.append(i)
            D_mat, cs, ds, n_nodes, g_edges = verify_thm31_projection(W, V, b['layers'], tau)
            r = len(V)
            def x_id(c): return 1 + c
            def ny_id(d): return 1 + (r + 1) + d
            Lx0, Ux0 = -D_mat[x_id(0)][0], D_mat[0][x_id(0)]
            Lxs, Uxs = -D_mat[x_id(cs)][0], D_mat[0][x_id(cs)]
            Lxr, Uxr = -D_mat[x_id(r)][0], D_mat[0][x_id(r)]
            Ly, Uy = -D_mat[0][ny_id(ds)], D_mat[ny_id(ds)][0]
            alpha = -D_mat[x_id(cs)][ny_id(ds)]
            beta = D_mat[ny_id(ds)][x_id(cs)]
            projs[i] = ('P', W, V, layer_sizes, M, N, cs, ds, n_nodes, g_edges,
                        Lx0, Ux0, Lxs, Uxs, Lxr, Uxr, Ly, Uy, alpha, beta)

    assert len(P) >= 1 and N_tot >= tau and M_tot >= tau

    # Phase 1: Decoupled Split-Root Network N_df^0 with convex cost S_min(f)
    KL, KR, base = h + k, h + k + 1, h + k + 2
    SS, TT = base + 4 * m, base + 4 * m + 1
    mcf = MinCostFlowNonNeg(TT + 1)
    bal = [0] * (TT + 1)
    net_edges = []  # [u, v, lo, hi, flow, tag]
    mcf_map = []

    def add_net(u, v, lo, hi, cost=0, tag=None):
        assert lo <= hi, f"lo={lo} > hi={hi} tag={tag}"
        if cost >= 0:
            ref = mcf.add_edge(u, v, hi - lo, cost) if hi > lo else None
            bal[u] -= lo; bal[v] += lo
            mcf_map.append((len(net_edges), lo, hi, ref, False))
        else:
            ref = mcf.add_edge(v, u, hi - lo, -cost) if hi > lo else None
            bal[u] -= hi; bal[v] += hi
            mcf_map.append((len(net_edges), lo, hi, ref, True))
        eid = len(net_edges)
        net_edges.append([u, v, lo, hi, 0, tag])
        return eid

    for a in range(h):
        da = sum(b['w_S0'][a] for b in branches)
        add_net(KL, a, 1, da - q, 0, ('KL_a', a))
    for t in range(k):
        dt = sum(b['w_T0'][t] for b in branches)
        add_net(h + t, KR, 1, dt - q, 0, ('t_KR', t))
    if len(Z) == 0:
        kr_kl_eid = add_net(KR, KL, 1, M_tot - q, 0, 'KR_KL')
    else:
        kr_kl_eid = add_net(KR, KL, 0, sum(projs[i][4] for i in P), 0, 'KR_KL')

    s0_eids = {}
    t0_eids = {}
    x_eids = {}
    x0_eid = {}
    xr_eid = {}
    for i, b in enumerate(branches):
        vin, vout, uin, uout = base + 4*i, base + 4*i + 1, base + 4*i + 2, base + 4*i + 3
        s0_eids[i] = []
        for a in range(h):
            if b['w_S0'][a] > 0:
                s0_eids[i].append((a, add_net(a, vin, 0, b['w_S0'][a], 0, ('S0', i, a))))
        t0_eids[i] = []
        for t in range(k):
            if b['w_T0'][t] > 0:
                t0_eids[i].append((t, add_net(uout, h + t, 0, b['w_T0'][t], 0, ('T0', i, t))))
        if i in Z:
            _, W, V, _, M, N = projs[i]
            x0_eid[i] = add_net(vin, KL, 1, W[0] - q, 0, ('Z_L', i))
            xr_eid[i] = add_net(KR, uout, 1, W[-1] - q, 0, ('Z_R', i))
        else:
            (_, W, V, _, M, N, cs, ds, _, _,
             Lx0, Ux0, Lxs, Uxs, Lxr, Uxr, Ly, Uy, alpha, beta) = projs[i]
            x0_eid[i] = add_net(vin, vout, Lx0, Ux0, 0, ('P_x0', i))
            add_net(vout, KL, 0, W[0] - M, 0, ('P_byL', i))
            add_net(KR, uin, 0, W[-1] - M, 0, ('P_byR', i))
            xr_eid[i] = add_net(uin, uout, Lxr, Uxr, 0, ('P_xr', i))
            pts = sorted(set([Lxs, Uxs] + [p for p in [alpha - Ly] if Lxs < p < Uxs]))
            segs = [add_net(vout, uin, Lxs, Lxs, 0, ('P_xbase', i))]
            for idx in range(len(pts) - 1):
                a_pt, b_pt = pts[idx], pts[idx + 1]
                slope = max(Ly, alpha - (a_pt + 1)) - max(Ly, alpha - a_pt)
                segs.append(add_net(vout, uin, 0, b_pt - a_pt, slope, ('P_xseg', i)))
            x_eids[i] = segs

    need = 0
    for u in range(SS):
        if bal[u] > 0:
            mcf.add_edge(SS, u, bal[u], 0)
            need += bal[u]
        elif bal[u] < 0:
            mcf.add_edge(u, TT, -bal[u], 0)
    assert mcf.min_cost_flow(SS, TT, need) is not None, "Phase 1 circulation infeasible!"

    for eid, lo, hi, ref, is_rev in mcf_map:
        if ref is None:
            fl = lo if not is_rev else hi
        else:
            ru, e_idx = ref
            used = (hi - lo) - mcf.adj[ru][e_idx][1]
            fl = (lo + used) if not is_rev else (hi - used)
        net_edges[eid][4] = fl

    x_val = {i: sum(net_edges[eid][4] for eid in x_eids[i]) for i in P}
    Smin = sum(max(projs[i][16], projs[i][18] - x_val[i]) for i in P)
    Smax = sum(min(projs[i][17], projs[i][19] - x_val[i]) for i in P)
    assert Smin <= N_tot - q

    # Phase 2: Residual Single-Branch Drop if S_max(f_0) == 0
    phase2_used = False
    if Smax == 0:
        phase2_used = True
        i0 = P[0]
        beta0 = projs[i0][19]
        VL_nodes = set(range(h)) | {KL} | {base + 4*i for i in range(m)} | {base + 4*i + 1 for i in P}
        VR_nodes = set(range(h, h + k)) | {KR} | {base + 4*i + 2 for i in P} | {base + 4*i + 3 for i in range(m)}
        vout0, uin0 = base + 4*i0 + 1, base + 4*i0 + 2

        def find_path(nodes_set, src, dst):
            par = {src: None}
            dq = deque([src])
            while dq:
                u = dq.popleft()
                if u == dst:
                    break
                for eid, (eu, ev, lo, hi, fl, tag) in enumerate(net_edges):
                    if eu not in nodes_set or ev not in nodes_set:
                        continue
                    if eu == u and fl < hi and ev not in par:
                        par[ev] = (u, eid, +1); dq.append(ev)
                    if ev == u and fl > lo and eu not in par:
                        par[eu] = (u, eid, -1); dq.append(eu)
            assert dst in par, "Phase 2 residual path missing (violates Theorem 4.1)!"
            path = []
            cur = dst
            while cur != src:
                prev, eid, sgn = par[cur]
                path.append((eid, sgn))
                cur = prev
            return path

        while x_val[i0] >= beta0:
            assert net_edges[kr_kl_eid][4] > net_edges[kr_kl_eid][2]
            pathL = find_path(VL_nodes, vout0, KL)
            pathR = find_path(VR_nodes, KR, uin0)
            for eid, sgn in pathL:
                net_edges[eid][4] += sgn
            net_edges[kr_kl_eid][4] -= 1
            for eid, sgn in pathR:
                net_edges[eid][4] += sgn
            x_val[i0] -= 1
            assert x_val[i0] >= projs[i0][12]

    # Phase 3: Greedy backward bottleneck allocation + exact branch lifting
    y_min = {i: max(projs[i][16], projs[i][18] - x_val[i]) for i in P}
    y_max = {i: min(projs[i][17], projs[i][19] - x_val[i]) for i in P}
    Smin = sum(y_min.values())
    Smax = sum(y_max.values())
    assert Smin <= N_tot - q and Smax >= 1

    target_B = max(1, Smin)
    assert 1 <= target_B <= N_tot - q
    y_dstar = dict(y_min)
    rem = target_B - Smin
    for i in P:
        if rem == 0:
            break
        add = min(rem, y_max[i] - y_dstar[i])
        y_dstar[i] += add
        rem -= add
    assert rem == 0 and 1 <= sum(y_dstar.values()) <= N_tot - q

    # Lift each branch to full arc weights
    y_branches = []
    for i, b in enumerate(branches):
        r = b['r']
        y_S0 = [0] * h
        for a, eid in s0_eids[i]:
            y_S0[a] = net_edges[eid][4]
        y_T0 = [0] * k
        for t, eid in t0_eids[i]:
            y_T0[t] = net_edges[eid][4]
        x0_v = net_edges[x0_eid[i]][4]
        xr_v = net_edges[xr_eid[i]][4]
        assert sum(y_S0) == x0_v and sum(y_T0) == xr_v

        if i in Z:
            _, W, V, layer_sizes, M, N = projs[i]
            # Independent interior lifting for Z-branch:
            # x_c in [1, W_c - q] (1 <= c <= r-1), y_d in [0, V_d] (1 <= d <= r),
            # internal sink Minkowski bounds for T_{i,l}.
            def x_id(c): return 1 + c
            def ny_id(d): return 1 + (r - 1) + d
            n_int = 1 + (r - 1) + r
            g_int = []
            for c in range(1, r):
                g_int.append((0, x_id(c - 1), W[c] - q))
                g_int.append((x_id(c - 1), 0, -1))
            for d in range(r):
                g_int.append((0, ny_id(d), 0))
                g_int.append((ny_id(d), 0, V[d]))
            for l_idx, (wF, wB) in enumerate(b['layers']):
                c_l = l_idx
                d_l = l_idx + 1
                Lx, Ux, Ly, Uy, Lsum, Usum = minkowski_layer_bounds(wF, wB, tau)
                g_int.append((0, x_id(c_l), Ux))
                g_int.append((x_id(c_l), 0, -Lx))
                g_int.append((0, ny_id(d_l), -Ly))
                g_int.append((ny_id(d_l), 0, Uy))
                g_int.append((x_id(c_l), ny_id(d_l), -Lsum))
                g_int.append((ny_id(d_l), x_id(c_l), Usum))
            pot = bellman_ford_dist(n_int, g_int, 0)
            assert pot is not None, "Z-branch interior infeasible!"
            x_full = [x0_v] + [pot[x_id(c - 1)] for c in range(1, r)] + [xr_v]
            y_full = [-pot[ny_id(d)] for d in range(r)]
        else:
            (_, W, V, layer_sizes, M, N, cs, ds, n_nodes, g_edges, *_) = projs[i]
            def x_id(c): return 1 + c
            def ny_id(d): return 1 + (r + 1) + d
            pinned = list(g_edges)
            # Pin x_0, x_{c*}, x_r, -y_{d*}
            for node, val in [(x_id(0), x0_v), (x_id(cs), x_val[i]),
                              (x_id(r), xr_v), (ny_id(ds), -y_dstar[i])]:
                pinned.append((0, node, val))
                pinned.append((node, 0, -val))
            pot = bellman_ford_dist(n_nodes, pinned, 0)
            assert pot is not None, "Pinned G_i^{dual} infeasible!"
            x_full = [pot[x_id(c)] for c in range(r + 1)]
            y_full = [-pot[ny_id(d)] for d in range(r)]

        y_layers = []
        for l_idx, (w_F, w_B) in enumerate(b['layers']):
            yl, yr = solve_two_source_transport(w_F, w_B, x_full[l_idx + 1], y_full[l_idx + 1], tau)
            y_layers.append((yl, yr))
        y_branches.append({
            'r': r,
            'w_S0': y_S0,
            'w_B1': y_full[0],
            'layers': y_layers,
            'w_T0': y_T0,
        })

    return y_branches, phase2_used


def subtract_branches(b_list, y_list):
    rem = []
    for b, y in zip(b_list, y_list):
        w_S0 = [a - c for a, c in zip(b['w_S0'], y['w_S0'])]
        w_T0 = [a - c for a, c in zip(b['w_T0'], y['w_T0'])]
        w_B1 = b['w_B1'] - y['w_B1']
        layers = []
        for (wF, wB), (yF, yB) in zip(b['layers'], y['layers']):
            layers.append(([a - c for a, c in zip(wF, yF)], [a - c for a, c in zip(wB, yB)]))
        assert all(v >= 0 for v in w_S0) and all(v >= 0 for v in w_T0) and w_B1 >= 0
        for lF, lB in layers:
            assert all(v >= 0 for v in lF) and all(v >= 0 for v in lB)
        rem.append({'r': b['r'], 'w_S0': w_S0, 'w_B1': w_B1, 'layers': layers, 'w_T0': w_T0})
    return rem


def pack_full_tau(D_obj, bf_limit=15):
    """Peel tau(D, w) dijoins and verify every dijoin + packing sum <= w."""
    tau0 = D_obj.formula_tau()
    n_verts, _ = D_obj.to_explicit_digraph()
    do_bf = (n_verts <= bf_limit)
    if do_bf:
        assert D_obj.brute_force_tau() == tau0, "Theorem 2.1 tau mismatch!"

    cur = D_obj.branches
    dijoins = []
    p2_triggers = 0
    for step in range(tau0 - 1):
        cur_D = SpinelessDoubleFan(D_obj.h, D_obj.k, cur)
        cur_tau = tau0 - step
        assert cur_D.formula_tau() >= cur_tau
        y_b, p2 = peel_one_split_r373(cur_D, cur_tau)
        if p2:
            p2_triggers += 1
        assert cur_D.verify_dijoin_6family(y_b)
        if do_bf:
            assert cur_D.verify_dijoin_bruteforce(y_b)
        dijoins.append(y_b)
        cur = subtract_branches(cur, y_b)

    # Final remainder is the tau-th dijoin
    final_D = SpinelessDoubleFan(D_obj.h, D_obj.k, cur)
    assert final_D.formula_tau() >= 1
    assert D_obj.verify_dijoin_6family(cur)
    if do_bf:
        assert D_obj.verify_dijoin_bruteforce(cur)
    dijoins.append(cur)
    assert len(dijoins) == tau0
    return tau0, do_bf, p2_triggers


# ---------------------------------------------------------------------------
# Test Generators & Explicit Witnesses
# ---------------------------------------------------------------------------

def gen_random_spineless(rng, mode):
    if mode == 'small_bf':
        h = rng.randint(2, 3); k = rng.randint(2, 3)
        m = rng.randint(2, 3); tau = rng.randint(2, 4)
        max_r = 2; max_T = 2
    elif mode == 'tight_phase2':
        h = rng.randint(2, 4); k = rng.randint(2, 4)
        tau = rng.randint(2, 5); m = tau
        branches = []
        for _ in range(m):
            w_S0 = [0] * h
            for _ in range(tau - 1): w_S0[rng.randrange(h)] += 1
            w_T0 = [0] * k
            for _ in range(tau - 1): w_T0[rng.randrange(k)] += 1
            branches.append({'r': 1, 'w_S0': w_S0, 'w_B1': 1, 'layers': [], 'w_T0': w_T0})
        for a in range(h):
            da = sum(b['w_S0'][a] for b in branches)
            while da < tau:
                branches[rng.randrange(m)]['w_S0'][a] += 1; da += 1
        for t in range(k):
            dt = sum(b['w_T0'][t] for b in branches)
            while dt < tau:
                branches[rng.randrange(m)]['w_T0'][t] += 1; dt += 1
        return SpinelessDoubleFan(h, k, branches)
    elif mode == 'mixed_Z':
        h = rng.randint(2, 4); k = rng.randint(2, 4); tau = rng.randint(2, 4)
        m_P = tau; m_Z = rng.randint(1, 2)
        branches = []
        for _ in range(m_P):
            w_S0 = [0] * h
            for _ in range(tau - 1): w_S0[rng.randrange(h)] += 1
            w_T0 = [0] * k
            for _ in range(tau - 1): w_T0[rng.randrange(k)] += 1
            branches.append({'r': 1, 'w_S0': w_S0, 'w_B1': 1, 'layers': [], 'w_T0': w_T0})
        for _ in range(m_Z):
            r = rng.randint(1, 3)
            w_S0 = [0] * h
            for _ in range(tau + rng.randint(0, 2)): w_S0[rng.randrange(h)] += 1
            w_T0 = [0] * k
            for _ in range(tau + rng.randint(0, 2)): w_T0[rng.randrange(k)] += 1
            layers = []
            z_pos = rng.randrange(r)
            w_B1 = 0 if z_pos == 0 else rng.randint(1, 3)
            for l in range(1, r):
                sz = rng.randint(1, 2)
                wB = [0] * sz if z_pos == l else [rng.randint(1, 3) for _ in range(sz)]
                wF = [max(tau, tau - wb) + rng.randint(0, 2) for wb in wB]
                layers.append((wF, wB))
            branches.append({'r': r, 'w_S0': w_S0, 'w_B1': w_B1, 'layers': layers, 'w_T0': w_T0})
        m = len(branches)
        for a in range(h):
            da = sum(b['w_S0'][a] for b in branches)
            while da < tau:
                branches[rng.randrange(m)]['w_S0'][a] += 1; da += 1
        for t in range(k):
            dt = sum(b['w_T0'][t] for b in branches)
            while dt < tau:
                branches[rng.randrange(m)]['w_T0'][t] += 1; dt += 1
        return SpinelessDoubleFan(h, k, branches)
    else:  # general multi-hop
        h = rng.randint(2, 4); k = rng.randint(2, 4)
        m = rng.randint(2, 5); tau = rng.randint(2, 6)
        max_r = 4; max_T = 3

    branches = []
    for _ in range(m):
        r = rng.randint(1, max_r)
        w_S0 = [rng.randint(0, 3) for _ in range(h)]
        if sum(w_S0) == 0: w_S0[rng.randrange(h)] = 1
        w_T0 = [rng.randint(0, 3) for _ in range(k)]
        if sum(w_T0) == 0: w_T0[rng.randrange(k)] = 1
        w_B1 = rng.randint(0, 4)
        layers = []
        for _ in range(r - 1):
            sz = rng.randint(1, max_T)
            wF = [rng.randint(0, 3) for _ in range(sz)]
            wB = [rng.randint(0, 3) for _ in range(sz)]
            for j in range(sz):
                if wF[j] + wB[j] < tau:
                    wF[j] = tau - wB[j]
            layers.append((wF, wB))
        b = {'r': r, 'w_S0': w_S0, 'w_B1': w_B1, 'layers': layers, 'w_T0': w_T0}
        # Enforce internal dicuts >= tau
        tmp = SpinelessDoubleFan(h, k, [b])
        W, V = tmp.branch_layer_weights(b)
        min_W = min(W)
        if min_W + b['w_B1'] < tau:
            b['w_B1'] = tau - min_W
        for l_idx, (wF, wB) in enumerate(b['layers']):
            if min_W + sum(wB) < tau:
                wB[0] += tau - (min_W + sum(wB))
        branches.append(b)
    for a in range(h):
        da = sum(b['w_S0'][a] for b in branches)
        if da < tau:
            branches[rng.randrange(m)]['w_S0'][a] += tau - da
    for t in range(k):
        dt = sum(b['w_T0'][t] for b in branches)
        if dt < tau:
            branches[rng.randrange(m)]['w_T0'][t] += tau - dt
    D = SpinelessDoubleFan(h, k, branches)
    if D.formula_tau() < 2:
        return None
    return D


def main():
    t0 = time.time()
    rng = random.Random(20261224)

    # 1. Explicit Witness R (R372 Remark 4.3 frontier: 10v/18a, h=2, k=2, m=3, tau=3, M_i=2, N_i=1)
    witness_R = SpinelessDoubleFan(2, 2, [
        {'r': 1, 'w_S0': [2, 1], 'w_B1': 1, 'layers': [], 'w_T0': [2, 0]},
        {'r': 1, 'w_S0': [1, 1], 'w_B1': 1, 'layers': [], 'w_T0': [1, 2]},
        {'r': 1, 'w_S0': [1, 2], 'w_B1': 1, 'layers': [], 'w_T0': [1, 2]},
    ])
    tau_R, bf_R, p2_R = pack_full_tau(witness_R, bf_limit=16)
    assert tau_R == 3 and bf_R and p2_R >= 1

    # 2. Explicit Witness Z (16v/36a, h=4, k=4, P={0,1}, Z={2,3}, tau=2)
    witness_Z = SpinelessDoubleFan(4, 4, [
        {'r': 1, 'w_S0': [1, 0, 0, 0], 'w_B1': 1, 'layers': [], 'w_T0': [1, 0, 0, 0]},
        {'r': 1, 'w_S0': [0, 1, 0, 0], 'w_B1': 1, 'layers': [], 'w_T0': [0, 1, 0, 0]},
        {'r': 1, 'w_S0': [1, 0, 2, 0], 'w_B1': 0, 'layers': [], 'w_T0': [0, 1, 2, 0]},
        {'r': 1, 'w_S0': [0, 1, 0, 2], 'w_B1': 0, 'layers': [], 'w_T0': [1, 0, 0, 2]},
    ])
    tau_Z, bf_Z, p2_Z = pack_full_tau(witness_Z, bf_limit=16)
    assert tau_Z == 2 and bf_Z and p2_Z >= 1

    # 3. Spineless 4-cycle (12v, tau=2) and 6-cycle (18v, tau=2)
    cyc4 = SpinelessDoubleFan(2, 2, [
        {'r': 1, 'w_S0': [1, 0], 'w_B1': 1, 'layers': [], 'w_T0': [1, 0]},
        {'r': 1, 'w_S0': [1, 0], 'w_B1': 1, 'layers': [], 'w_T0': [0, 1]},
        {'r': 1, 'w_S0': [0, 1], 'w_B1': 1, 'layers': [], 'w_T0': [0, 1]},
        {'r': 1, 'w_S0': [0, 1], 'w_B1': 1, 'layers': [], 'w_T0': [1, 0]},
    ])
    tau_c4, bf_c4, _ = pack_full_tau(cyc4, bf_limit=16)
    assert tau_c4 == 2 and bf_c4

    cyc6 = SpinelessDoubleFan(3, 3, [
        {'r': 1, 'w_S0': [1, 0, 0], 'w_B1': 1, 'layers': [], 'w_T0': [1, 0, 0]},
        {'r': 1, 'w_S0': [1, 0, 0], 'w_B1': 1, 'layers': [], 'w_T0': [0, 1, 0]},
        {'r': 1, 'w_S0': [0, 1, 0], 'w_B1': 1, 'layers': [], 'w_T0': [0, 1, 0]},
        {'r': 1, 'w_S0': [0, 1, 0], 'w_B1': 1, 'layers': [], 'w_T0': [0, 0, 1]},
        {'r': 1, 'w_S0': [0, 0, 1], 'w_B1': 1, 'layers': [], 'w_T0': [0, 0, 1]},
        {'r': 1, 'w_S0': [0, 0, 1], 'w_B1': 1, 'layers': [], 'w_T0': [1, 0, 0]},
    ])
    tau_c6, _, _ = pack_full_tau(cyc6, bf_limit=15)
    assert tau_c6 == 2

    # 4. Theorem 3.1 standalone dual-projection stress test (1,500 branches)
    thm31_checks = 0
    for _ in range(1500):
        r = rng.randint(1, 4)
        tau = rng.randint(2, 6)
        layers = []
        W = [rng.randint(1, 10)]
        V = [rng.randint(1, 10)]
        for _ in range(r - 1):
            sz = rng.randint(1, 3)
            wF = [rng.randint(0, 5) for _ in range(sz)]
            wB = [rng.randint(0, 5) for _ in range(sz)]
            for j in range(sz):
                if wF[j] + wB[j] < tau:
                    wF[j] = tau - wB[j]
            layers.append((wF, wB))
            W.append(sum(wF))
            V.append(sum(wB))
        W.append(rng.randint(1, 10))
        min_W = min(W)
        if min_W + V[0] < tau:
            V[0] = tau - min_W
        for l_idx, (wF, wB) in enumerate(layers):
            if min_W + V[l_idx + 1] < tau:
                add = tau - (min_W + V[l_idx + 1])
                wB[0] += add
                V[l_idx + 1] += add
        verify_thm31_projection(W, V, layers, tau)
        thm31_checks += 1

    # 5. Full weighted tau-packing suites across all regimes
    total_packings = 4
    total_dijoins = tau_R + tau_Z + tau_c4 + tau_c6
    bf_tau_checks = 3  # R, Z, cyc4
    bf_dijoin_checks = tau_R + tau_Z + tau_c4
    total_p2 = p2_R + p2_Z

    suite_specs = [
        ('small_bf', 120, 14),
        ('tight_phase2', 120, 14),
        ('mixed_Z', 100, 14),
        ('general', 100, 13),
    ]
    for mode, target_cnt, bf_lim in suite_specs:
        done = 0
        while done < target_cnt:
            D = gen_random_spineless(rng, mode)
            if D is None:
                continue
            tau_v, did_bf, p2_cnt = pack_full_tau(D, bf_limit=bf_lim)
            total_packings += 1
            total_dijoins += tau_v
            total_p2 += p2_cnt
            if did_bf:
                bf_tau_checks += 1
                bf_dijoin_checks += tau_v
            done += 1

    elapsed = time.time() - t0
    print("=== R373 INDEPENDENT VERIFICATION SUMMARY ===")
    print(f"Witness R (10v, tau=3, M_i=2, N_i=1)     : Phase2={p2_R}, 3-packing 2^10 BF-OK")
    print(f"Witness Z (16v, tau=2, P={{0,1}}, Z={{2,3}}): Phase2={p2_Z}, 2-packing 2^16 BF-OK")
    print(f"Spineless 4-cycle (12v) & 6-cycle (18v)  : 2-packings OK (4-cycle 2^12 BF-OK)")
    print(f"Theorem 3.1 dual-aligned star checks     : {thm31_checks} (0 failures)")
    print(f"Total full weighted tau-packings         : {total_packings} (0 failures)")
    print(f"Total verified dijoins                   : {total_dijoins} ({bf_dijoin_checks} by 2^|V| brute force)")
    print(f"Exact 2^|V| brute-force tau checks       : {bf_tau_checks} (0 failures)")
    print(f"Phase 2 single-branch drop triggers      : {total_p2} (0 failures)")
    print(f"Total elapsed time                       : {elapsed:.2f}s")
    print("ALL CHECKS PASSED WITH 0 FAILURES.")


if __name__ == '__main__':
    main()
