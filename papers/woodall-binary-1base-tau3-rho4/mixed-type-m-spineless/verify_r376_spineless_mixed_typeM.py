#!/usr/bin/env python3
"""
Independent pure-Python (stdlib-only) verification suite for R376:
  "Weighted Woodall Packing in Spineless Both-Ends-Non-Singleton Mixed
   Sink-and-Source-Expanded Odd-Hop Theta-Digraphs via Dual-Bottleneck
   Star Projection and Fixed-Target Pure Hoffman Circulation"

Author: Ximing Wang
Formalization status: Unformalized in Lean 4.
Seed: 20261224 (deterministic).

Verifies:
  1. Theorem 2.1: Exact dicut characterization & closed-form tau(D, w)
     against exhaustive 2^|V| subset enumeration on small instances (|V| <= 14).
  2. Theorem 3.1: Exact 4-variable Dual-Bottleneck Star Projection
     (x_0, x_{c*}, x_r, y_{d*}) for Type M branches (simultaneously containing
     non-singleton source layers S_ell AND non-singleton sink layers T_{ell'}
     inside the same r-hop branch, with |T_1| = |S_r| = 1 and no adjacent
     expanded internal layers).
  3. Theorem 4.1: Strongly polynomial (1, tau - 1)-split via Phase 1 convex
     min-cost circulation + Phase 2 fixed-target pure Hoffman circulation
     (when S_max(f_0) == 0, setting x_{i_0} = beta_{i_0} - 1 directly in one
     feasible circulation, whose existence is proved by unit-drop flow on V_L
     and V_R) + Phase 3 greedy backward bottleneck allocation & exact branch
     lifting, closing peeling induction unconditionally with all zero-weight
     structural arcs retained.
  4. Proposition 5.1: Explicit witnesses S1, S2 (Phase 2 triggered), and S3.
"""

import random
import time
from collections import deque

INF = 10**12


# ---------------------------------------------------------------------------
# Pure Python stdlib network primitives: APSP, Dinic, MinCostFlow (non-neg/BF)
# ---------------------------------------------------------------------------

def solve_apsp(n, edges):
    dist = [[INF] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0
    for u, v, w in edges:
        if w < dist[u][v]:
            dist[u][v] = w
    for k in range(n):
        dk = dist[k]
        for i in range(n):
            dik = dist[i][k]
            if dik == INF:
                continue
            di = dist[i]
            for j in range(n):
                nd = dik + dk[j]
                if nd < di[j]:
                    di[j] = nd
    for i in range(n):
        if dist[i][i] < 0:
            return None
    return dist


class MinCostFlow:
    """SPFA successive shortest paths (supports negative arc costs on DAGs/no neg cycles)."""
    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap, cost):
        idx = len(self.adj[u])
        self.adj[u].append([v, cap, cost, len(self.adj[v])])
        self.adj[v].append([u, 0, -cost, idx])
        return (u, idx)

    def min_cost_flow(self, s, t, need):
        n = self.n
        total_cost = 0
        flow = 0
        while flow < need:
            dist = [INF] * n
            pv = [-1] * n
            pe = [-1] * n
            inq = [False] * n
            dist[s] = 0
            dq = deque([s])
            inq[s] = True
            while dq:
                u = dq.popleft()
                inq[u] = False
                du = dist[u]
                for i, (v, cap, cost, rev) in enumerate(self.adj[u]):
                    if cap > 0 and du + cost < dist[v]:
                        dist[v] = du + cost
                        pv[v] = u
                        pe[v] = i
                        if not inq[v]:
                            dq.append(v)
                            inq[v] = True
            if dist[t] == INF:
                return None
            add_f = need - flow
            v = t
            while v != s:
                u = pv[v]
                add_f = min(add_f, self.adj[u][pe[v]][1])
                v = u
            flow += add_f
            total_cost += add_f * dist[t]
            v = t
            while v != s:
                u = pv[v]
                e = self.adj[u][pe[v]]
                e[1] -= add_f
                self.adj[v][e[3]][1] += add_f
                v = u
        return total_cost


def solve_bounded_circulation(n_nodes, arcs):
    """
    Solve a bounded circulation problem with optional integer costs.
    arcs: list of (u, v, lo, hi, cost).
    Handles negative costs safely by flipping negative-cost arcs to nonnegative costs
    (substituting x' = (hi - lo) - x), so SPFA never sees negative-cost cycles!
    Returns list of integer flows [f_0, ..., f_{m-1}] or None if infeasible.
    """
    SS = n_nodes
    TT = n_nodes + 1
    mcf = MinCostFlow(n_nodes + 2)
    bal = [0] * n_nodes
    refs = []
    for u, v, lo, hi, cost in arcs:
        if lo > hi:
            return None
        if cost >= 0:
            bal[u] -= lo
            bal[v] += lo
            cap = hi - lo
            if cap > 0:
                ref = mcf.add_edge(u, v, cap, cost)
            else:
                ref = None
            refs.append((lo, hi, ref, False))
        else:
            # Flip: push hi along (u, v), allow returning up to (hi - lo) along (v, u) at cost -cost > 0
            bal[u] -= hi
            bal[v] += hi
            cap = hi - lo
            if cap > 0:
                ref = mcf.add_edge(v, u, cap, -cost)
            else:
                ref = None
            refs.append((lo, hi, ref, True))

    need = 0
    for u in range(n_nodes):
        if bal[u] > 0:
            mcf.add_edge(SS, u, bal[u], 0)
            need += bal[u]
        elif bal[u] < 0:
            mcf.add_edge(u, TT, -bal[u], 0)

    res = mcf.min_cost_flow(SS, TT, need)
    if res is None:
        return None

    flows = []
    for lo, hi, ref, is_rev in refs:
        if ref is None:
            fl = lo if not is_rev else hi
        else:
            ru, eidx = ref
            used = (hi - lo) - mcf.adj[ru][eidx][1]
            fl = (lo + used) if not is_rev else (hi - used)
        assert lo <= fl <= hi
        flows.append(fl)
    return flows


# ---------------------------------------------------------------------------
# Type M Branch Representation & Explicit Digraph Builder
# ---------------------------------------------------------------------------
# A spineless Type M instance is a dict:
#   'h': |S_0| >= 1, 'k': |T_0| >= 1,
#   'branches': list of Type M branch dicts, each having:
#     'r': hop parameter >= 1
#     't_sz': list of length r, t_sz[0] == 1, t_sz[ell-1] = |T_ell| >= 1
#     's_sz': list of length r, s_sz[r-1] == 1, s_sz[ell-1] = |S_ell| >= 1
#             (no adjacent internal layers both >= 2:
#              for ell=1..r: not (t_sz[ell-1]>=2 and s_sz[ell-1]>=2),
#              for ell=1..r-1: not (s_sz[ell-1]>=2 and t_sz[ell]>=2))
#     'w_S0': list of length h (weights S_0 -> t_1)
#     'w_T0': list of length k (weights s_r -> T_0)
#     'F_mid': list of length r-1; F_mid[ell-1] is list of length max(s_sz[ell-1], t_sz[ell])
#              representing F_ell = S_ell x T_{ell+1} (at least one side is singleton)
#     'B_mid': list of length r; B_mid[ell-1] is list of length max(s_sz[ell-1], t_sz[ell-1])
#              representing B_ell = S_ell x T_ell (at least one side is singleton)

def validate_typeM_branch(b):
    r = b['r']
    ts = b['t_sz']
    ss = b['s_sz']
    assert r >= 1 and len(ts) == r and len(ss) == r
    assert ts[0] == 1 and ss[r - 1] == 1
    for ell in range(r):
        assert not (ts[ell] >= 2 and ss[ell] >= 2), "Adjacent (T_ell, S_ell) both non-singleton!"
    for ell in range(r - 1):
        assert not (ss[ell] >= 2 and ts[ell + 1] >= 2), "Adjacent (S_ell, T_{ell+1}) both non-singleton!"


def build_explicit_digraph(inst):
    """Return (n_verts, arcs) with ALL structural arcs retained (including weight 0)."""
    h, k = inst['h'], inst['k']
    nxt = h + k
    arcs = []
    for b in inst['branches']:
        validate_typeM_branch(b)
        r = b['r']
        ts, ss = b['t_sz'], b['s_sz']
        T_nodes = []
        S_nodes = []
        for ell in range(r):
            T_nodes.append(list(range(nxt, nxt + ts[ell])))
            nxt += ts[ell]
            S_nodes.append(list(range(nxt, nxt + ss[ell])))
            nxt += ss[ell]
        # F_0: S_0 -> T_1[0]
        t1 = T_nodes[0][0]
        for a in range(h):
            arcs.append((a, t1, b['w_S0'][a]))
        # B_ell: S_ell -> T_ell (ell = 0..r-1)
        for ell in range(r):
            bw = b['B_mid'][ell]
            if ss[ell] == 1:
                s0 = S_nodes[ell][0]
                for idx, tv in enumerate(T_nodes[ell]):
                    arcs.append((s0, tv, bw[idx]))
            else:
                t0 = T_nodes[ell][0]
                for idx, sv in enumerate(S_nodes[ell]):
                    arcs.append((sv, t0, bw[idx]))
        # F_ell: S_ell -> T_{ell+1} (ell = 0..r-2)
        for ell in range(r - 1):
            fw = b['F_mid'][ell]
            if ss[ell] == 1:
                s0 = S_nodes[ell][0]
                for idx, tv in enumerate(T_nodes[ell + 1]):
                    arcs.append((s0, tv, fw[idx]))
            else:
                t0 = T_nodes[ell + 1][0]
                for idx, sv in enumerate(S_nodes[ell]):
                    arcs.append((sv, t0, fw[idx]))
        # F_r: S_r[0] -> T_0
        sr = S_nodes[r - 1][0]
        for t in range(k):
            arcs.append((sr, h + t, b['w_T0'][t]))
    return nxt, arcs


def branch_layer_sums(b):
    r = b['r']
    W = [sum(b['w_S0'])] + [sum(b['F_mid'][ell]) for ell in range(r - 1)] + [sum(b['w_T0'])]
    V = [sum(b['B_mid'][ell]) for ell in range(r)]
    return W, V


def formula_tau(inst):
    """Exact closed-form tau(D, w) from Theorem 2.1."""
    h, k = inst['h'], inst['k']
    dS0 = [sum(b['w_S0'][a] for b in inst['branches']) for a in range(h)]
    dT0 = [sum(b['w_T0'][t] for b in inst['branches']) for t in range(k)]
    M_tot = 0
    N_tot = 0
    locs = dS0 + dT0
    for b in inst['branches']:
        r = b['r']
        ts, ss = b['t_sz'], b['s_sz']
        W, V = branch_layer_sums(b)
        M_tot += min(W)
        N_tot += min(V)
        # All pairwise F_c U B_d local dicuts
        for wc in W:
            for vd in V:
                locs.append(wc + vd)
        # Sink stars on expanded T_ell (ell >= 2, 0-indexed ell >= 1)
        for ell in range(1, r):
            if ts[ell] >= 2:
                for wf, wb in zip(b['F_mid'][ell - 1], b['B_mid'][ell]):
                    locs.append(wf + wb)
        # Source stars on expanded S_ell (ell <= r-1, 0-indexed ell <= r-2)
        for ell in range(r - 1):
            if ss[ell] >= 2:
                for wb, wf in zip(b['B_mid'][ell], b['F_mid'][ell]):
                    locs.append(wb + wf)
    locs.extend([M_tot, N_tot])
    return min(locs), M_tot, N_tot, dS0, dT0


def brute_force_tau(n_verts, arcs):
    """Exact 2^|V| subset enumeration of minimum dicut weight."""
    best = INF
    for mask in range(1, (1 << n_verts) - 1):
        valid = True
        cut_w = 0
        for u, v, w in arcs:
            in_u = (mask >> u) & 1
            in_v = (mask >> v) & 1
            if not in_u and in_v:
                valid = False
                break
            if in_u and not in_v:
                cut_w += w
        if valid and cut_w < best:
            best = cut_w
    return best


def verify_dijoin_bf(n_verts, arcs):
    return brute_force_tau(n_verts, arcs) >= 1


# ---------------------------------------------------------------------------
# Theorem 3.1: Dual-Bottleneck Star Projection for Type M Branches
# ---------------------------------------------------------------------------

def build_typeM_projection(b, q, check_star=False):
    r = b['r']
    ts, ss = b['t_sz'], b['s_sz']
    W, V = branch_layer_sums(b)
    M = min(W)
    N = min(V)
    c_star = W.index(M)
    d_star = V.index(N)  # 0-indexed in 0..r-1

    n_vars = 2 * r + 2
    def ix(c): return 1 + c
    def iy(d): return r + 2 + d  # z_{d+1} = -y_{d+1}, d in 0..r-1

    edges = []
    for c in range(r + 1):
        edges.append((ix(c), 0, 0))
        edges.append((0, ix(c), W[c]))
    for d in range(r):
        edges.append((0, iy(d), 0))
        edges.append((iy(d), 0, V[d]))
    # Pairwise F_c U B_{d+1}
    for c in range(r + 1):
        for d in range(r):
            edges.append((ix(c), iy(d), -1))
            edges.append((iy(d), ix(c), W[c] + V[d] - q))
    # Expanded sink layers T_{ell+1} (ell = 1..r-1)
    for ell in range(1, r):
        if ts[ell] >= 2:
            wF = b['F_mid'][ell - 1]
            wB = b['B_mid'][ell]
            ps = ts[ell]
            Lx = sum(max(0, 1 - wb) for wb in wB)
            Ux = sum(min(wf, wf + wb - q) for wf, wb in zip(wF, wB))
            Ly = sum(max(0, 1 - wf) for wf in wF)
            Uy = sum(min(wb, wf + wb - q) for wf, wb in zip(wF, wB))
            edges.extend([
                (ix(ell), 0, -Lx), (0, ix(ell), Ux),
                (0, iy(ell), -Ly), (iy(ell), 0, Uy),
                (ix(ell), iy(ell), -ps),
                (iy(ell), ix(ell), W[ell] + V[ell] - q * ps),
            ])
    # Expanded source layers S_{ell+1} (ell = 0..r-2)
    for ell in range(r - 1):
        if ss[ell] >= 2:
            wB = b['B_mid'][ell]
            wF = b['F_mid'][ell]
            sz = ss[ell]
            Lx = sum(max(0, 1 - wb) for wb in wB)
            Ux = sum(min(wf, wf + wb - q) for wf, wb in zip(wF, wB))
            Ly = sum(max(0, 1 - wf) for wf in wF)
            Uy = sum(min(wb, wf + wb - q) for wf, wb in zip(wF, wB))
            edges.extend([
                (ix(ell + 1), 0, -Lx), (0, ix(ell + 1), Ux),
                (0, iy(ell), -Ly), (iy(ell), 0, Uy),
                (ix(ell + 1), iy(ell), -sz),
                (iy(ell), ix(ell + 1), W[ell + 1] + V[ell] - q * sz),
            ])
    # Bottleneck alignment
    for c in range(r + 1):
        if c != c_star:
            edges.append((ix(c), ix(c_star), 0))
            edges.append((ix(c_star), ix(c), W[c] - M))
    for d in range(r):
        if d != d_star:
            edges.append((iy(d_star), iy(d), 0))
            edges.append((iy(d), iy(d_star), V[d] - N))

    dist = solve_apsp(n_vars, edges)
    assert dist is not None, "Type M difference-constraint system infeasible!"

    x0, xs, xr, yd = ix(0), ix(c_star), ix(r), iy(d_star)
    if check_star:
        assert dist[x0][xs] == 0 and dist[xs][x0] == W[0] - M
        assert dist[xr][xs] == 0 and dist[xs][xr] == W[r] - M
        assert dist[x0][xr] == dist[x0][xs] + dist[xs][xr]
        assert dist[xr][x0] == dist[xr][xs] + dist[xs][x0]
        for xa in (x0, xr):
            assert dist[xa][yd] == min(dist[xa][xs] + dist[xs][yd], dist[xa][0] + dist[0][yd])
            assert dist[yd][xa] == min(dist[yd][xs] + dist[xs][xa], dist[yd][0] + dist[0][xa])

    return {
        'r': r, 'W': W, 'V': V, 'M': M, 'N': N, 'c_star': c_star, 'd_star': d_star,
        'n_vars': n_vars, 'edges': edges,
        'Lx0': -dist[x0][0], 'Ux0': dist[0][x0],
        'Lxs': -dist[xs][0], 'Uxs': dist[0][xs],
        'Lxr': -dist[xr][0], 'Uxr': dist[0][xr],
        'Ly': -dist[0][yd], 'Uy': dist[yd][0],
        'alpha': -dist[xs][yd], 'beta': dist[yd][xs],
    }


def split_layer_pairs(wF, wB, sumF, sumB, q):
    """
    Given parallel pairs (wF[j], wB[j]) with wF[j] + wB[j] >= q + 1 and target totals
    sumF, sumB satisfying the Minkowski layer bounds, return integer splits (f, b) with
    0 <= f[j] <= wF[j], 0 <= b[j] <= wB[j], 1 <= f[j] + b[j] <= wF[j] + wB[j] - q,
    sum(f) == sumF, sum(b) == sumB.
    Uses a tiny 2-source transportation circulation (100% exact).
    """
    m = len(wF)
    # Nodes: 0=S_F, 1=S_B, 2..m+1 = pair nodes, m+2 = T
    SF, SB, TT = 0, 1, m + 2
    arcs = []
    f_idx = []
    b_idx = []
    for j in range(m):
        f_idx.append(len(arcs))
        arcs.append((SF, 2 + j, 0, wF[j], 0))
        b_idx.append(len(arcs))
        arcs.append((SB, 2 + j, 0, wB[j], 0))
        arcs.append((2 + j, TT, 1, wF[j] + wB[j] - q, 0))
    arcs.append((TT, SF, sumF, sumF, 0))
    arcs.append((TT, SB, sumB, sumB, 0))
    fl = solve_bounded_circulation(m + 3, arcs)
    assert fl is not None, "Layer pair split infeasible!"
    f_out = [fl[i] for i in f_idx]
    b_out = [fl[i] for i in b_idx]
    assert sum(f_out) == sumF and sum(b_out) == sumB
    for j in range(m):
        assert 0 <= f_out[j] <= wF[j] and 0 <= b_out[j] <= wB[j]
        assert 1 <= f_out[j] + b_out[j] <= wF[j] + wB[j] - q
    return f_out, b_out


def lift_typeM_branch(b, pr, x0_val, xs_val, xr_val, yd_val, wS0_split, wT0_split, q):
    """Extend (x_0, x_{c*}, x_r, y_{d*}) to an exact integer arc-weight split on branch b."""
    r = b['r']
    ts, ss = b['t_sz'], b['s_sz']
    n_vars = pr['n_vars']
    def ix(c): return 1 + c
    def iy(d): return r + 2 + d

    edges = list(pr['edges'])
    # Pin x_0, x_{c*}, x_r, z_{d*} = -y_{d*}
    for node, val in [(ix(0), x0_val), (ix(pr['c_star']), xs_val),
                      (ix(r), xr_val), (iy(pr['d_star']), -yd_val)]:
        edges.append((0, node, val))
        edges.append((node, 0, -val))

    dist = solve_apsp(n_vars, edges)
    assert dist is not None, "Lifting pinned (x0, xs, xr, yd) infeasible!"
    # Potential from node 0: val(v) = dist[0][v] satisfies val(v) - val(u) <= w(u, v)
    x_tot = [dist[0][ix(c)] for c in range(r + 1)]
    y_tot = [-dist[0][iy(d)] for d in range(r)]
    assert x_tot[0] == x0_val and x_tot[pr['c_star']] == xs_val
    assert x_tot[r] == xr_val and y_tot[pr['d_star']] == yd_val

    F_mid = [None] * (r - 1)
    B_mid = [None] * r
    # First split expanded sink layers T_{ell+1} (ell = 1..r-1): couples F_mid[ell-1] and B_mid[ell]
    for ell in range(1, r):
        if ts[ell] >= 2:
            f_sp, b_sp = split_layer_pairs(b['F_mid'][ell - 1], b['B_mid'][ell],
                                           x_tot[ell], y_tot[ell], q)
            F_mid[ell - 1] = f_sp
            B_mid[ell] = b_sp
    # Next split expanded source layers S_{ell+1} (ell = 0..r-2): couples B_mid[ell] and F_mid[ell]
    for ell in range(r - 1):
        if ss[ell] >= 2:
            b_sp, f_sp = split_layer_pairs(b['B_mid'][ell], b['F_mid'][ell],
                                           y_tot[ell], x_tot[ell + 1], q)
            B_mid[ell] = b_sp
            F_mid[ell] = f_sp
    # Fill remaining singleton-to-singleton layers directly
    for ell in range(r - 1):
        if F_mid[ell] is None:
            assert len(b['F_mid'][ell]) == 1
            F_mid[ell] = [x_tot[ell + 1]]
    for ell in range(r):
        if B_mid[ell] is None:
            assert len(b['B_mid'][ell]) == 1
            B_mid[ell] = [y_tot[ell]]

    return {
        'r': r, 't_sz': list(ts), 's_sz': list(ss),
        'w_S0': list(wS0_split), 'w_T0': list(wT0_split),
        'F_mid': F_mid, 'B_mid': B_mid,
    }


# ---------------------------------------------------------------------------
# Theorem 4.1: Strongly Polynomial (1, q)-Split for Spineless Type M
#              with Z-Branch Decoupling (N_i = 0) & Phase 2 Unit-Drop
# ---------------------------------------------------------------------------

def lift_typeM_Z_branch(b, x0_val, xr_val, wS0_split, wT0_split, q):
    """
    Lift a decoupled Z-branch (N_i == 0) of Type M given outer splits (wS0_split, wT0_split)
    with x0_val = sum(wS0_split) in [1, W_0 - q] and xr_val = sum(wT0_split) in [1, W_r - q].
    Enforces 1 <= x_c <= W_c - q (all 0 <= c <= r), 0 <= y_d <= V_d (all 1 <= d <= r),
    and all Type M expanded sink/source Minkowski layer bounds (negative-cycle-free via w/tau).
    """
    r = b['r']
    ts, ss = b['t_sz'], b['s_sz']
    W, V = branch_layer_sums(b)
    n_vars = 2 * r + 2
    def ix(c): return 1 + c
    def iy(d): return r + 2 + d  # z_{d+1} = -y_{d+1}

    edges = []
    # Pin x_0 and x_r
    edges.extend([(0, ix(0), x0_val), (ix(0), 0, -x0_val)])
    edges.extend([(0, ix(r), xr_val), (ix(r), 0, -xr_val)])
    # Interior forward bounds: 1 <= x_c <= W[c] - q
    for c in range(1, r):
        edges.append((ix(c), 0, -1))
        edges.append((0, ix(c), W[c] - q))
    # Backward box bounds: 0 <= y_d <= V[d] (so -V[d] <= z_d <= 0)
    for d in range(r):
        edges.append((0, iy(d), 0))
        edges.append((iy(d), 0, V[d]))
    # Pairwise F_c U B_{d+1} cuts
    for c in range(r + 1):
        for d in range(r):
            edges.append((ix(c), iy(d), -1))
            edges.append((iy(d), ix(c), W[c] + V[d] - q))
    # Expanded sink layers T_{ell+1} (ell = 1..r-1)
    for ell in range(1, r):
        if ts[ell] >= 2:
            wF, wB, ps = b['F_mid'][ell - 1], b['B_mid'][ell], ts[ell]
            Lx = sum(max(0, 1 - wb) for wb in wB)
            Ux = sum(min(wf, wf + wb - q) for wf, wb in zip(wF, wB))
            Ly = sum(max(0, 1 - wf) for wf in wF)
            Uy = sum(min(wb, wf + wb - q) for wf, wb in zip(wF, wB))
            edges.extend([
                (ix(ell), 0, -Lx), (0, ix(ell), Ux),
                (0, iy(ell), -Ly), (iy(ell), 0, Uy),
                (ix(ell), iy(ell), -ps),
                (iy(ell), ix(ell), W[ell] + V[ell] - q * ps),
            ])
    # Expanded source layers S_{ell+1} (ell = 0..r-2)
    for ell in range(r - 1):
        if ss[ell] >= 2:
            wB, wF, sz = b['B_mid'][ell], b['F_mid'][ell], ss[ell]
            Lx = sum(max(0, 1 - wb) for wb in wB)
            Ux = sum(min(wf, wf + wb - q) for wf, wb in zip(wF, wB))
            Ly = sum(max(0, 1 - wf) for wf in wF)
            Uy = sum(min(wb, wf + wb - q) for wf, wb in zip(wF, wB))
            edges.extend([
                (ix(ell + 1), 0, -Lx), (0, ix(ell + 1), Ux),
                (0, iy(ell), -Ly), (iy(ell), 0, Uy),
                (ix(ell + 1), iy(ell), -sz),
                (iy(ell), ix(ell + 1), W[ell + 1] + V[ell] - q * sz),
            ])

    dist = solve_apsp(n_vars, edges)
    assert dist is not None, "Z-branch Type M interior lifting infeasible!"
    x_tot = [dist[0][ix(c)] for c in range(r + 1)]
    y_tot = [-dist[0][iy(d)] for d in range(r)]
    assert x_tot[0] == x0_val and x_tot[r] == xr_val

    F_mid = [None] * (r - 1)
    B_mid = [None] * r
    for ell in range(1, r):
        if ts[ell] >= 2:
            f_sp, b_sp = split_layer_pairs(b['F_mid'][ell - 1], b['B_mid'][ell],
                                           x_tot[ell], y_tot[ell], q)
            F_mid[ell - 1] = f_sp
            B_mid[ell] = b_sp
    for ell in range(r - 1):
        if ss[ell] >= 2:
            b_sp, f_sp = split_layer_pairs(b['B_mid'][ell], b['F_mid'][ell],
                                           y_tot[ell], x_tot[ell + 1], q)
            B_mid[ell] = b_sp
            F_mid[ell] = f_sp
    for ell in range(r - 1):
        if F_mid[ell] is None:
            F_mid[ell] = [x_tot[ell + 1]]
    for ell in range(r):
        if B_mid[ell] is None:
            B_mid[ell] = [y_tot[ell]]

    return {
        'r': r, 't_sz': list(ts), 's_sz': list(ss),
        'w_S0': list(wS0_split), 'w_T0': list(wT0_split),
        'F_mid': F_mid, 'B_mid': B_mid,
    }


def build_and_solve_net(inst, projs, P_set, Z_set, M_tot, N_tot, dS0, dT0, q,
                        pin_branch=None, pin_x=None, keep_convex=True):
    """
    Build decoupled split-root pure Hoffman circulation N_M^0:
      - P_set = {i : N_i >= 1}: full 4-variable Dual-Bottleneck Star Projection crossing (V_L, V_R).
      - Z_set = {i : N_i == 0}: detached from (V_L, V_R) via v_{i,in} -> K_L [1, W_0 - q]
        and K_R -> u_{i,out} [1, W_r - q].
      - Return arc (K_R, K_L): [1, M_tot - q] if Z_set empty, else [0, sum_{i in P} M_i].
    """
    h, k = inst['h'], inst['k']
    branches = inst['branches']
    m = len(branches)
    KL, KR = h + k, h + k + 1
    base = h + k + 2
    n_nodes = base + 4 * m

    arcs = []
    def add(u, v, lo, hi, cost=0):
        idx = len(arcs)
        arcs.append((u, v, lo, hi, cost))
        return idx

    for a in range(h):
        add(KL, a, 1, dS0[a] - q, 0)
    for t in range(k):
        add(h + t, KR, 1, dT0[t] - q, 0)

    if len(Z_set) == 0:
        l_ret, u_ret = 1, M_tot - q
    else:
        l_ret, u_ret = 0, sum(projs[i]['M'] for i in P_set)
    kr_kl_idx = add(KR, KL, l_ret, u_ret, 0)

    s0_idx, t0_idx, x0_idx, xr_idx, xs_segs = {}, {}, {}, {}, {}
    for i, b in enumerate(branches):
        vin, vout, uin, uout = base + 4 * i, base + 4 * i + 1, base + 4 * i + 2, base + 4 * i + 3
        s0_idx[i] = [add(a, vin, 0, b['w_S0'][a], 0) for a in range(h)]
        t0_idx[i] = [add(uout, h + t, 0, b['w_T0'][t], 0) for t in range(k)]

        if i in Z_set:
            W_b, _ = branch_layer_sums(b)
            x0_idx[i] = add(vin, KL, 1, W_b[0] - q, 0)
            xr_idx[i] = add(KR, uout, 1, W_b[-1] - q, 0)
            xs_segs[i] = []
        else:
            pr = projs[i]
            x0_idx[i] = add(vin, vout, pr['Lx0'], pr['Ux0'], 0)
            add(vout, KL, 0, pr['W'][0] - pr['M'], 0)
            add(KR, uin, 0, pr['W'][-1] - pr['M'], 0)
            xr_idx[i] = add(uin, uout, pr['Lxr'], pr['Uxr'], 0)

            Lxs, Uxs = pr['Lxs'], pr['Uxs']
            if pin_branch is not None and i == pin_branch:
                xs_segs[i] = [add(vout, uin, pin_x, pin_x, 0)]
            elif keep_convex:
                theta = max(Lxs, min(Uxs, pr['alpha'] - pr['Ly']))
                segs = [add(vout, uin, Lxs, Lxs, 0)]
                if theta > Lxs:
                    segs.append(add(vout, uin, 0, theta - Lxs, -1))
                if Uxs > theta:
                    segs.append(add(vout, uin, 0, Uxs - theta, 0))
                xs_segs[i] = segs
            else:
                xs_segs[i] = [add(vout, uin, Lxs, Uxs, 0)]

    fl = solve_bounded_circulation(n_nodes, arcs)
    assert fl is not None, "Decoupled N_M^0 circulation infeasible!"

    x_val = [sum(fl[idx] for idx in xs_segs[i]) if i in P_set else 0 for i in range(m)]
    x0_val = [fl[x0_idx[i]] for i in range(m)]
    xr_val = [fl[xr_idx[i]] for i in range(m)]
    wS0_sp = [[fl[idx] for idx in s0_idx[i]] for i in range(m)]
    wT0_sp = [[fl[idx] for idx in t0_idx[i]] for i in range(m)]
    return fl[kr_kl_idx], x_val, x0_val, xr_val, wS0_sp, wT0_sp


def peel_one_split(inst, tau, stats=None, check_star=False):
    assert tau >= 2
    q = tau - 1
    _, M_tot, N_tot, dS0, dT0 = formula_tau(inst)
    branches = inst['branches']
    m = len(branches)

    P_set = set()
    Z_set = set()
    projs = [None] * m
    for i, b in enumerate(branches):
        _, V_b = branch_layer_sums(b)
        if min(V_b) >= 1:
            P_set.add(i)
            projs[i] = build_typeM_projection(b, q, check_star=check_star)
            if stats is not None and check_star:
                stats['star_M'] += 1
        else:
            Z_set.add(i)

    # Phase 1: minimize S_min(f) over P_set
    _, x_val, x0_val, xr_val, wS0_sp, wT0_sp = build_and_solve_net(
        inst, projs, P_set, Z_set, M_tot, N_tot, dS0, dT0, q, keep_convex=True
    )
    y_min = [max(projs[i]['Ly'], projs[i]['alpha'] - x_val[i]) if i in P_set else 0 for i in range(m)]
    y_max = [min(projs[i]['Uy'], projs[i]['beta'] - x_val[i]) if i in P_set else 0 for i in range(m)]
    Smin = sum(y_min)
    Smax = sum(y_max)
    assert Smin <= N_tot - q

    # Phase 2: if Smax == 0, unit-drop existence theorem on decoupled V_L, V_R guarantees
    # that ANY i0 in P_set admits a feasible circulation with x_{i0} = beta_{i0} - 1
    # and S_min <= 1 <= N_tot - q, S_max >= 1 (solved in ONE strongly polynomial call!).
    if Smax == 0:
        if stats is not None:
            stats['phase2_fixed'] += 1
        i0 = min(P_set)
        target_x = projs[i0]['beta'] - 1
        assert target_x >= projs[i0]['Lxs']
        _, x_val, x0_val, xr_val, wS0_sp, wT0_sp = build_and_solve_net(
            inst, projs, P_set, Z_set, M_tot, N_tot, dS0, dT0, q,
            pin_branch=i0, pin_x=target_x, keep_convex=True
        )
        y_min = [max(projs[i]['Ly'], projs[i]['alpha'] - x_val[i]) if i in P_set else 0 for i in range(m)]
        y_max = [min(projs[i]['Uy'], projs[i]['beta'] - x_val[i]) if i in P_set else 0 for i in range(m)]
        Smin = sum(y_min)
        Smax = sum(y_max)

    assert Smin <= N_tot - q and Smax >= 1, f"Bounds failed: Smin={Smin}, Smax={Smax}, N_tot-q={N_tot-q}"

    # Phase 3: Greedy backward bottleneck allocation over P_set in [1, N_tot - q]
    target_B = max(1, Smin)
    yd_val = list(y_min)
    rem = target_B - Smin
    for i in sorted(P_set):
        give = min(rem, y_max[i] - y_min[i])
        yd_val[i] += give
        rem -= give
    assert rem == 0 and 1 <= sum(yd_val) <= N_tot - q

    # Lift each Type M branch exactly
    b1_list = []
    bq_list = []
    for i, b in enumerate(branches):
        if i in P_set:
            b1 = lift_typeM_branch(b, projs[i], x0_val[i], x_val[i], xr_val[i], yd_val[i],
                                   wS0_sp[i], wT0_sp[i], q)
        else:
            b1 = lift_typeM_Z_branch(b, x0_val[i], xr_val[i], wS0_sp[i], wT0_sp[i], q)
        bq = subtract_branch(b, b1)
        b1_list.append(b1)
        bq_list.append(bq)

    inst1 = {'h': inst['h'], 'k': inst['k'], 'branches': b1_list}
    instq = {'h': inst['h'], 'k': inst['k'], 'branches': bq_list}
    return inst1, instq


def subtract_branch(b, b1):
    r = b['r']
    return {
        'r': r, 't_sz': list(b['t_sz']), 's_sz': list(b['s_sz']),
        'w_S0': [w - x for w, x in zip(b['w_S0'], b1['w_S0'])],
        'w_T0': [w - x for w, x in zip(b['w_T0'], b1['w_T0'])],
        'F_mid': [[w - x for w, x in zip(fw, fx)] for fw, fx in zip(b['F_mid'], b1['F_mid'])],
        'B_mid': [[w - x for w, x in zip(bw, bx)] for bw, bx in zip(b['B_mid'], b1['B_mid'])],
    }


def full_peeling_pack(inst, stats, check_bf=False, check_star=True):
    nv, orig_arcs = build_explicit_digraph(inst)
    tau, _, _, _, _ = formula_tau(inst)
    if check_bf and nv <= 14:
        bf_t = brute_force_tau(nv, orig_arcs)
        assert bf_t == tau, f"Formula tau={tau} != BF tau={bf_t}!"
        stats['bf_tau'] += 1

    layers = []
    cur = inst
    rem_tau = tau
    while rem_tau >= 2:
        l1, lq = peel_one_split(cur, rem_tau, stats=stats, check_star=check_star)
        layers.append(l1)
        cur = lq
        rem_tau -= 1
    layers.append(cur)
    assert len(layers) == tau

    sum_w = [0] * len(orig_arcs)
    for lay in layers:
        nvl, arcs_l = build_explicit_digraph(lay)
        assert nvl == nv and len(arcs_l) == len(orig_arcs)
        for idx, (u, v, w) in enumerate(arcs_l):
            assert w >= 0
            sum_w[idx] += w
        tl, _, _, _, _ = formula_tau(lay)
        assert tl >= 1
        stats['dijoins'] += 1
        if check_bf and nv <= 14:
            assert verify_dijoin_bf(nv, arcs_l), "Layer failed 2^|V| BF dijoin check!"
            stats['bf_dijoins'] += 1

    for idx, (u, v, w) in enumerate(orig_arcs):
        assert sum_w[idx] == w
    stats['packings'] += 1
    return tau


# ---------------------------------------------------------------------------
# Explicit Witnesses (Proposition 5.1)
# ---------------------------------------------------------------------------

def witness_S1():
    """
    Witness S1: Spineless both-ends-non-singleton Type M (|S_0|=2, |T_0|=2,
    1 branch with r=3 having BOTH |S_1|=2 AND |T_3|=2 simultaneously inside
    the SAME 7-hop alternating branch!).
    Vertices: 2 (S_0) + 2 (T_0) + (1+2) + (1+1) + (2+1) = 12 vertices.
    Structural arcs: 2 (F_0) + 2 (B_1) + 2 (F_1) + 1 (B_2) + 2 (F_2) + 2 (B_3) + 2 (F_3) = 13 arcs.
    Wait: add a second 3-hop branch (r=1, 2 internal vertices, 5 arcs) or keep 1 branch?
    With 1 branch: 12v/13a, M_tot = 2, N_tot = 2, tau = 2, 2^12 BF-OK!
    Let's include a 2-branch version? 12 + 2 = 14v (still 2^14 BF-OK in 0.05s!)
    Actually 14v has 2^14 = 16,384 subsets -> very fast, AND shows 2 parallel branches!
    """
    return {
        'h': 2, 'k': 2,
        'branches': [
            {
                'r': 3,
                't_sz': [1, 1, 2],  # T_3 has size 2 (sink-expanded!)
                's_sz': [2, 1, 1],  # S_1 has size 2 (source-expanded!) -> BOTH inside same branch!
                'w_S0': [1, 1],
                'w_T0': [1, 1],
                'F_mid': [[1, 1], [1, 1]],      # F_1 (len 2 from S_1), F_2 (len 2 into T_3)
                'B_mid': [[1, 1], [2], [1, 1]], # B_1 (len 2 from S_1), B_2 (len 1), B_3 (len 2 into T_3)
            },
            {
                'r': 1,
                't_sz': [1],
                's_sz': [1],
                'w_S0': [1, 1],
                'w_T0': [1, 1],
                'F_mid': [],
                'B_mid': [[2]],
            },
        ],
    }


def witness_S2():
    """
    Witness S2: Spineless Type M (14v/18a, tau=3) explicitly triggering Phase 2
    fixed-target pure Hoffman circulation (S_max(f_0) == 0 in Phase 1).
    h=2, k=2, 2 branches: Branch 0 is Type M (r=3, |S_1|=2, |T_3|=2), Branch 1 is r=1
    with zero backward weight (N_1=0) and large forward weights so Phase 1 pushes x_0 = beta_0.
    """
    return {
        'h': 2, 'k': 2,
        'branches': [
            {
                'r': 3,
                't_sz': [1, 1, 2],
                's_sz': [2, 1, 1],
                'w_S0': [1, 3],
                'w_T0': [1, 2],
                'F_mid': [[2, 1], [3, 1]],
                'B_mid': [[1, 2], [3], [2, 3]],  # N_0 = 3
            },
            {
                'r': 1,
                't_sz': [1],
                's_sz': [1],
                'w_S0': [3, 2],
                'w_T0': [3, 3],
                'F_mid': [],
                'B_mid': [[0]],                  # N_1 = 0 -> N_tot = 3 = tau!
            },
        ],
    }


def witness_S3():
    """
    Witness S3: Larger multi-branch spineless Type M (|S_0|=3, |T_0|=3, 3 branches):
      - Branch 0: r=5 with |S_1|=2, |T_3|=3, |S_4|=2 (2 expanded source + 1 expanded sink)
      - Branch 1: r=4 with |T_2|=2, |S_3|=2 (1 expanded sink + 1 expanded source)
      - Branch 2: r=3 with |S_1|=3, |T_3|=2
    """
    return {
        'h': 3, 'k': 3,
        'branches': [
            {
                'r': 5,
                't_sz': [1, 1, 3, 1, 1],
                's_sz': [2, 1, 1, 2, 1],
                'w_S0': [1, 1, 1],
                'w_T0': [1, 1, 1],
                'F_mid': [[2, 1], [1, 2, 1], [3], [1, 2]],
                'B_mid': [[1, 2], [3], [2, 1, 2], [2, 1], [3]],
            },
            {
                'r': 4,
                't_sz': [1, 2, 1, 1],
                's_sz': [1, 1, 2, 1],
                'w_S0': [1, 1, 1],
                'w_T0': [1, 1, 1],
                'F_mid': [[2, 1], [3], [2, 1]],
                'B_mid': [[3], [1, 2], [1, 2], [3]],
            },
            {
                'r': 3,
                't_sz': [1, 1, 2],
                's_sz': [3, 1, 1],
                'w_S0': [1, 1, 1],
                'w_T0': [1, 1, 1],
                'F_mid': [[1, 2, 1], [2, 2]],
                'B_mid': [[2, 1, 2], [3], [1, 2]],
            },
        ],
    }


def random_typeM_branch(rng, h, k, r, force_both=False, max_expand=3):
    t_sz = [1] * r
    s_sz = [1] * r
    if force_both and r >= 3:
        # Force at least one expanded S_ell and one expanded T_{ell'}
        s_sz[0] = rng.randint(2, max_expand)
        t_sz[r - 1] = rng.randint(2, max_expand)
        # Optionally expand more non-adjacent positions
        for pos in range(2, 2 * r - 4):
            if pos % 2 == 0:
                ell = pos // 2
                if t_sz[ell] == 1 and t_sz[ell + 1] == 1 and rng.random() < 0.4:
                    s_sz[ell] = rng.randint(2, max_expand)
            else:
                ell = pos // 2 + 1
                if s_sz[ell - 1] == 1 and s_sz[ell] == 1 and rng.random() < 0.4:
                    t_sz[ell] = rng.randint(2, max_expand)
    else:
        prev = False
        for pos in range(2 * r - 2):
            if not prev and rng.random() < 0.5:
                sz = rng.randint(2, max_expand)
                if pos % 2 == 0:
                    s_sz[pos // 2] = sz
                else:
                    t_sz[pos // 2 + 1] = sz
                prev = True
            else:
                prev = False

    w_S0 = [rng.randint(0, 3) for _ in range(h)]
    w_T0 = [rng.randint(0, 3) for _ in range(k)]
    F_mid = [[rng.randint(0, 3) for _ in range(max(s_sz[ell], t_sz[ell + 1]))] for ell in range(r - 1)]
    B_mid = [[rng.randint(0, 3) for _ in range(max(s_sz[ell], t_sz[ell]))] for ell in range(r)]
    return {'r': r, 't_sz': t_sz, 's_sz': s_sz, 'w_S0': w_S0, 'w_T0': w_T0, 'F_mid': F_mid, 'B_mid': B_mid}


def main():
    t0 = time.time()
    rng = random.Random(20261224)
    stats = {
        'star_M': 0, 'packings': 0, 'dijoins': 0,
        'bf_tau': 0, 'bf_dijoins': 0, 'phase2_fixed': 0,
    }

    # 1. Witness S1 (14v/18a, r=3 with BOTH |S_1|=2 and |T_3|=2, 2^14 BF-OK)
    s1 = witness_S1()
    nv1, arcs1 = build_explicit_digraph(s1)
    tau1 = full_peeling_pack(s1, stats, check_bf=True, check_star=True)

    # 2. Witness S2 (14v/18a, Phase 2 fixed-target unit-drop triggered, 2^14 BF-OK)
    p2_before = stats['phase2_fixed']
    s2 = witness_S2()
    nv2, arcs2 = build_explicit_digraph(s2)
    tau2 = full_peeling_pack(s2, stats, check_bf=True, check_star=True)
    p2_s2 = stats['phase2_fixed'] - p2_before

    # 3. Witness S3 (larger 3-branch Type M, |S_0|=|T_0|=3, r=5,4,3)
    s3 = witness_S3()
    nv3, arcs3 = build_explicit_digraph(s3)
    tau3 = full_peeling_pack(s3, stats, check_bf=False, check_star=True)

    # 4. Small random suite with 2^|V| brute-force tau & dijoin checks (|V| <= 14)
    bf_target = 180
    attempts = 0
    while stats['bf_tau'] < bf_target and attempts < 8000:
        attempts += 1
        h, k = 2, 2
        b0 = random_typeM_branch(rng, h, k, r=3, force_both=True, max_expand=2)
        b1 = random_typeM_branch(rng, h, k, r=1, force_both=False, max_expand=1)
        inst = {'h': h, 'k': k, 'branches': [b0, b1]}
        nv, _ = build_explicit_digraph(inst)
        if nv > 14:
            continue
        tau, _, _, _, _ = formula_tau(inst)
        if tau < 2:
            continue
        full_peeling_pack(inst, stats, check_bf=True, check_star=True)

    # 5. Larger multi-branch Type M suite (r in {3,4,5}, |S_0|,|T_0| in {2,3}, 2..3 branches)
    large_target = 250
    large_done = 0
    attempts = 0
    while large_done < large_target and attempts < 10000:
        attempts += 1
        h = rng.randint(2, 3)
        k = rng.randint(2, 3)
        nb = rng.randint(2, 3)
        branches = [random_typeM_branch(rng, h, k, r=rng.randint(3, 5), force_both=True, max_expand=3)
                    for _ in range(nb)]
        inst = {'h': h, 'k': k, 'branches': branches}
        tau, _, _, _, _ = formula_tau(inst)
        if tau < 2:
            continue
        full_peeling_pack(inst, stats, check_bf=False, check_star=True)
        large_done += 1

    # 6. Targeted Phase 2 fixed-target circulation stress suite (zero-backward side branch)
    p2_target = stats['phase2_fixed'] + 15
    attempts = 0
    while stats['phase2_fixed'] < p2_target and attempts < 8000:
        attempts += 1
        h, k = 2, 2
        b0 = random_typeM_branch(rng, h, k, r=3, force_both=True, max_expand=2)
        b1 = {
            'r': 1, 't_sz': [1], 's_sz': [1],
            'w_S0': [rng.randint(2, 4) for _ in range(h)],
            'w_T0': [rng.randint(2, 4) for _ in range(k)],
            'F_mid': [],
            'B_mid': [[0]],
        }
        inst = {'h': h, 'k': k, 'branches': [b0, b1]}
        tau, _, _, _, _ = formula_tau(inst)
        if tau < 2:
            continue
        full_peeling_pack(inst, stats, check_bf=False, check_star=True)

    elapsed = time.time() - t0
    print("=== R376 INDEPENDENT VERIFICATION SUMMARY ===")
    print(f"Witness S1 ({nv1}v/{len(arcs1)}a, tau={tau1}, r=3 S_1=2 & T_3=2) : {tau1}-packing 2^{nv1} BF-OK")
    print(f"Witness S2 ({nv2}v/{len(arcs2)}a, tau={tau2}, Phase 2 hits={p2_s2}) : {tau2}-packing 2^{nv2} BF-OK")
    print(f"Witness S3 ({nv3}v/{len(arcs3)}a, tau={tau3}, 3-branch r=5,4,3)   : {tau3}-packing OK")
    print(f"Theorem 3.1 Type M dual-bottleneck star checks : {stats['star_M']} (0 failures)")
    print(f"Total full weighted tau-packings               : {stats['packings']} (0 failures)")
    print(f"Phase 2 fixed-target circulation activations   : {stats['phase2_fixed']} (0 failures)")
    print(f"Total verified dijoins                         : {stats['dijoins']} ({stats['bf_dijoins']} by 2^|V| brute force)")
    print(f"Exact 2^|V| brute-force tau checks             : {stats['bf_tau']} (0 failures)")
    print(f"Total elapsed time                             : {elapsed:.2f}s")
    print("ALL CHECKS PASSED WITH 0 FAILURES.")


if __name__ == "__main__":
    main()
