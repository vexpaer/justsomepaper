#!/usr/bin/env python3
"""
Independent Pure-Python Verification Suite for R377:
Weighted Woodall Packing in Oriented Tree-Shaped Non-Singleton Layered Hybrid
Theta-Networks via Tree-Hub Paired-Root Pure Hoffman Circulation.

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
    """
    Build the exact difference-constraint graph G_i for a Type M branch
    (hop parameter r >= 1, end-singleton t_1 = s_r = 1, alternating independent
    set condition min(t_l, s_l) = 1 and min(s_l, t_{l+1}) = 1), compute APSP,
    verify exact 3-variable star-projection invariance around x_{c*}, and return
    (c_star, M_i, W0, Wr, bounds_dict, dist_matrix).
    """
    r = br['r']
    W = [sum(w for _, _, w in br['F'][c]) for c in range(r + 1)]
    V = [sum(w for _, _, w in br['B'][d]) for d in range(r)]  # index d = 0..r-1 -> B_{d+1}
    M_i = min(W)
    c_star = W.index(M_i)

    # Nodes in difference-constraint graph:
    # 0 = zero reference
    # 1..r+1 = x_0..x_r
    # r+2..2r+1 = z_1..z_r (where z_d = -y_d)
    N = 2 * r + 2
    INF = 10**15
    dist = [[INF] * N for _ in range(N)]
    for i in range(N):
        dist[i][i] = 0

    def add_diff(u, v, rhs):
        # v - u <= rhs  <=>  arc u -> v of weight rhs
        if rhs < dist[u][v]:
            dist[u][v] = rhs

    # Box bounds for x_c: 0 <= x_c <= W_c
    for c in range(r + 1):
        xc = 1 + c
        add_diff(0, xc, W[c])      # x_c - 0 <= W_c
        add_diff(xc, 0, 0)         # 0 - x_c <= 0  (x_c >= 0)

    # Box bounds for y_d = -z_d: 0 <= y_d <= V_d  <=>  -V_d <= z_d <= 0
    for d in range(r):
        zd = r + 2 + d
        add_diff(0, zd, 0)         # z_d <= 0
        add_diff(zd, 0, V[d])      # -z_d <= V_d

    # Star inequalities: 0 <= x_c - x_{c*} <= W_c - M_i
    xcs = 1 + c_star
    for c in range(r + 1):
        xc = 1 + c
        add_diff(xc, xcs, 0)              # x_{c*} - x_c <= 0
        add_diff(xcs, xc, W[c] - M_i)     # x_c - x_{c*} <= W_c - M_i

    # Pairwise local branch cuts: 1 <= x_c + y_d <= W_c + V_d - q
    # x_c - z_d >= 1  <=>  z_d - x_c <= -1  <=>  arc x_c -> z_d of weight -1
    # x_c - z_d <= W_c + V_d - q  <=>  arc z_d -> x_c of weight W_c + V_d - q
    for c in range(r + 1):
        xc = 1 + c
        for d in range(r):
            zd = r + 2 + d
            add_diff(xc, zd, -1)
            add_diff(zd, xc, W[c] + V[d] - q)

    # Per-layer star bounds on expanded sink layers T_l (l=1..r-1 in 0-based, i.e., T_2..T_r)
    # T_l (0-based idx l >= 1) is fed by F[l] (from singleton s_{l-1}) and B[l] (from singleton s_l)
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

    # Per-layer star bounds on expanded source layers S_l (l=0..r-2 in 0-based, i.e., S_1..S_{r-1})
    # S_l (0-based idx l <= r-2) feeds B[l] (to singleton t_l) and F[l+1] (to singleton t_{l+1})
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

    # Floyd-Warshall APSP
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
        assert dist[i][i] >= 0, f"Negative cycle in Type M APSP at node {i}"

    # Verify exact 3-variable star-projection invariance around x_{c*}:
    # (1) dist(x_a, x_{c*}) == 0 and dist(x_{c*}, x_a) == W_a - M_i for a in {0, r}
    #     (modulo box-bound tightenings: min(dist_direct, -L_a + U_b))
    x0 = 1
    xr = 1 + r
    L0, U0 = -dist[x0][0], dist[0][x0]
    Lcs, Ucs = -dist[xcs][0], dist[0][xcs]
    Lr, Ur = -dist[xr][0], dist[0][xr]
    assert dist[x0][xr] == min(dist[x0][xcs] + dist[xcs][xr], -L0 + Ur), "Star factorization failed (0->r)!"
    assert dist[xr][x0] == min(dist[xr][xcs] + dist[xcs][x0], -Lr + U0), "Star factorization failed (r->0)!"
    assert dist[x0][xcs] == min(0, -L0 + Ucs), "Star direct bound failed (0->c*)!"
    assert dist[xcs][x0] == min(W[0] - M_i, -Lcs + U0), "Star direct bound failed (c*->0)!"
    assert dist[xr][xcs] == min(0, -Lr + Ucs), "Star direct bound failed (r->c*)!"
    assert dist[xcs][xr] == min(W[r] - M_i, -Lcs + Ur), "Star direct bound failed (c*->r)!"

    bounds = {
        'L0': L0, 'U0': U0, 'Lcs': Lcs, 'Ucs': Ucs, 'Lr': Lr, 'Ur': Ur,
        'W': W, 'V': V, 'c_star': c_star, 'M_i': M_i
    }
    return bounds, dist


def extend_typeM_and_reconstruct(br, q, x0_val, xcs_val, xr_val, f0_arcs, fr_arcs):
    """
    Given integral boundary values (x0_val, xcs_val, xr_val) from the circulation,
    extend to an integral point (x_0..x_r, y_1..y_r) in P_i by iterative APSP
    clamping, then reconstruct exact per-arc weights on all internal layers using
    exact two-source bounded transport (NOT naive greedy!).
    """
    r = br['r']
    bounds, dist0 = solve_typeM_star_projection(br, q)
    W, V, c_star = bounds['W'], bounds['V'], bounds['c_star']
    N = 2 * r + 2
    dist = [row[:] for row in dist0]
    INF = 10**15

    def clamp_var(idx, val):
        # Fix var[idx] = val: var[idx] - 0 <= val and 0 - var[idx] <= -val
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
        assert dist[idx][idx] >= 0 and dist[0][0] >= 0, "Clamping created negative cycle!"

    clamp_var(1, x0_val)
    clamp_var(1 + c_star, xcs_val)
    clamp_var(1 + r, xr_val)

    vals = [0] * N
    for idx in range(1, N):
        lo = -dist[idx][0]
        hi = dist[0][idx]
        assert lo <= hi, f"Empty interval [{lo}, {hi}] at idx {idx}"
        vals[idx] = lo
        clamp_var(idx, lo)

    x_vals = [vals[1 + c] for c in range(r + 1)]
    y_vals = [-vals[r + 2 + d] for d in range(r)]

    # Reconstruct arc weights:
    # F[0] and F[r] are already given by f0_arcs and fr_arcs from the main circulation.
    w1_F = [None] * (r + 1)
    w1_B = [None] * r
    w1_F[0] = f0_arcs
    w1_F[r] = fr_arcs

    def two_source_transport(keys, wA_map, wB_map, targetA, targetB):
        """
        Exact two-source bounded transport:
        Find integers a_v in [0, wA[v]], b_v in [0, wB[v]] with
        1 <= a_v + b_v <= wA[v] + wB[v] - q, sum a_v = targetA, sum b_v = targetB.
        Solved via a tiny exact Dinic network (total flow = targetA + targetB).
        """
        m_k = len(keys)
        # Nodes: srcA=0, srcB=1, verts=2..2+m_k-1, sink=2+m_k, SS, TT
        srcA, srcB = 0, 1
        sink = 2 + m_k
        SS, TT = sink + 1, sink + 2
        g = Dinic(TT + 1)
        bal = [0] * (TT + 1)

        def add_lb(u, v, lo, hi):
            assert lo <= hi, f"Transport invalid bounds [{lo}, {hi}]"
            bal[v] += lo
            bal[u] -= lo
            return (lo, g.add_edge(u, v, hi - lo))

        # Supply targetA into srcA, targetB into srcB, demand targetA + targetB out of sink
        bal[srcA] += targetA
        bal[srcB] += targetB
        bal[sink] -= (targetA + targetB)

        refsA = []
        refsB = []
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
        fl = g.max_flow(SS, TT)
        assert fl == need, f"Two-source transport infeasible! {fl} != {need}"
        outA = {}
        for k, lo, (u, eidx, cap) in refsA:
            outA[k] = lo + (cap - g.adj[u][eidx][1])
        outB = {}
        for k, lo, (u, eidx, cap) in refsB:
            outB[k] = lo + (cap - g.adj[u][eidx][1])
        return outA, outB

    # First handle all expanded sink layers T_l (1 <= l <= r-1): pairs (F[l], B[l])
    for l in range(1, r):
        if len(br['T'][l]) >= 2:
            T_l = br['T'][l]
            f_map = {v: w for _, v, w in br['F'][l]}
            b_map = {v: w for _, v, w in br['B'][l]}
            outF, outB = two_source_transport(T_l, f_map, b_map, x_vals[l], y_vals[l])
            w1_F[l] = [(u, v, outF[v]) for u, v, _ in br['F'][l]]
            w1_B[l] = [(u, v, outB[v]) for u, v, _ in br['B'][l]]

    # Next handle all expanded source layers S_l (0 <= l <= r-2): pairs (B[l], F[l+1])
    for l in range(0, r - 1):
        if len(br['S'][l]) >= 2:
            S_l = br['S'][l]
            b_map = {u: w for u, _, w in br['B'][l]}
            f_map = {u: w for u, _, w in br['F'][l + 1]}
            outB, outF = two_source_transport(S_l, b_map, f_map, y_vals[l], x_vals[l + 1])
            w1_B[l] = [(u, v, outB[u]) for u, v, _ in br['B'][l]]
            w1_F[l + 1] = [(u, v, outF[u]) for u, v, _ in br['F'][l + 1]]

    # Remaining unassigned internal blocks are single-arc blocks (1x1)!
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
# Oriented Tree-Shaped Hybrid Theta-Network Theta_T
# ---------------------------------------------------------------------------

def build_tree_instance(rng, tree_edges, layer_sizes, allow_D=True, allow_A=True, allow_M=True,
                        max_A=1, max_M=1, max_D=1, require_E_prob=0.6):
    num_nodes = len(layer_sizes)
    v_id = 0
    X = []
    for x in range(num_nodes):
        X.append(list(range(v_id, v_id + layer_sizes[x])))
        v_id += layer_sizes[x]

    edge_data = []
    for x, y in tree_edges:
        has_E = (not allow_D) or (rng.random() < require_E_prob)
        E_arcs = [[u, v, rng.randint(0, 4)] for u in X[x] for v in X[y]] if has_E else []

        D_spines = []
        n_D = (0 if has_E else 1) if allow_D else 0
        if allow_D and has_E and max_D > 0 and rng.random() < 0.35:
            n_D = 1
        for _ in range(n_D):
            L = rng.randint(1, 3)
            U = list(range(v_id, v_id + L))
            v_id += L
            fin = [[u, U[0], rng.randint(0, 4)] for u in X[x]]
            path = [[U[i], U[i + 1], rng.randint(1, 5)] for i in range(L - 1)]
            fout = [[U[-1], v, rng.randint(0, 4)] for v in X[y]]
            D_spines.append({'U': U, 'in': fin, 'path': path, 'out': fout})

        A_branches = []
        if allow_A and max_A > 0:
            for _ in range(rng.randint(0, max_A)):
                t_sz = rng.randint(1, 2)
                s_sz = rng.randint(1, 2)
                T1 = list(range(v_id, v_id + t_sz)); v_id += t_sz
                S1 = list(range(v_id, v_id + s_sz)); v_id += s_sz
                F0 = [[u, t, rng.randint(0, 3)] for u in X[x] for t in T1]
                B1 = [[s, t, rng.randint(0, 3)] for s in S1 for t in T1]
                F1 = [[s, v, rng.randint(0, 3)] for s in S1 for v in X[y]]
                A_branches.append({'T1': T1, 'S1': S1, 'F0': F0, 'B1': B1, 'F1': F1})

        M_branches = []
        if allow_M and max_M > 0:
            for _ in range(rng.randint(0, max_M)):
                r = rng.randint(2, 4)
                # Alternating independent-set sizes: t_0 = 1, s_{r-1} = 1,
                # min(t_l, s_l) = 1, min(s_l, t_{l+1}) = 1
                t_sz = [1] * r
                s_sz = [1] * r
                # Randomly expand non-adjacent internal layers
                # Sequence of internal layers: S_0, T_1, S_1, T_2, ..., S_{r-2}, T_{r-1}
                # (length 2r - 2; indices 0..2r-3)
                seq_len = 2 * r - 2
                prev_exp = False
                for pos in range(seq_len):
                    if not prev_exp and rng.random() < 0.55:
                        sz = rng.randint(2, 3)
                        if pos % 2 == 0:
                            s_sz[pos // 2] = sz
                        else:
                            t_sz[(pos + 1) // 2] = sz
                        prev_exp = True
                    else:
                        prev_exp = False
                T_layers = []
                S_layers = []
                for l in range(r):
                    T_layers.append(list(range(v_id, v_id + t_sz[l]))); v_id += t_sz[l]
                    S_layers.append(list(range(v_id, v_id + s_sz[l]))); v_id += s_sz[l]
                F_blocks = []
                F_blocks.append([[u, T_layers[0][0], rng.randint(0, 3)] for u in X[x]])
                for l in range(1, r):
                    F_blocks.append([[s, t, rng.randint(0, 3)] for s in S_layers[l - 1] for t in T_layers[l]])
                F_blocks.append([[S_layers[r - 1][0], v, rng.randint(0, 3)] for v in X[y]])
                B_blocks = []
                for l in range(r):
                    B_blocks.append([[s, t, rng.randint(0, 3)] for s in S_layers[l] for t in T_layers[l]])
                M_branches.append({'r': r, 'T': T_layers, 'S': S_layers, 'F': F_blocks, 'B': B_blocks})

        edge_data.append({'x': x, 'y': y, 'E': E_arcs, 'D': D_spines, 'A': A_branches, 'M': M_branches})
    return v_id, X, edge_data


def get_all_arcs(edge_data):
    arcs = []
    for ed in edge_data:
        for u, v, w in ed['E']:
            arcs.append((u, v, w))
        for sp in ed['D']:
            for u, v, w in sp['in'] + sp['path'] + sp['out']:
                arcs.append((u, v, w))
        for br in ed['A']:
            for u, v, w in br['F0'] + br['B1'] + br['F1']:
                arcs.append((u, v, w))
        for br in ed['M']:
            for blk in br['F'] + br['B']:
                for u, v, w in blk:
                    arcs.append((u, v, w))
    return arcs


def formula_tau_tree(num_nodes, X, tree_edges, edge_data):
    """Exact closed-form tau(Theta_T, w) from Theorem 2.1."""
    d_in = {x: {v: 0 for v in X[x]} for x in range(num_nodes)}
    d_out = {x: {v: 0 for v in X[x]} for x in range(num_nodes)}
    in_deg = [0] * num_nodes
    out_deg = [0] * num_nodes
    for x, y in tree_edges:
        out_deg[x] += 1
        in_deg[y] += 1

    M_fwd = []
    eo_sum = []
    ei_sum = []
    tau_loc = 10**18

    for ed in edge_data:
        x, y = ed['x'], ed['y']
        wE = sum(w for _, _, w in ed['E'])
        eo = wE
        ei_s = wE
        for u, v, w in ed['E']:
            d_out[x][u] += w
            d_in[y][v] += w
        mf = wE

        for sp in ed['D']:
            win = sum(w for _, _, w in sp['in'])
            wout = sum(w for _, _, w in sp['out'])
            wpath = [w for _, _, w in sp['path']]
            ms = min([win, wout] + wpath)
            mf += ms
            eo += win
            ei_s += wout
            for u, _, w in sp['in']:
                d_out[x][u] += w
            for _, v, w in sp['out']:
                d_in[y][v] += w

        for br in ed['A']:
            W0 = sum(w for _, _, w in br['F0'])
            W1 = sum(w for _, _, w in br['F1'])
            mf += min(W0, W1)
            eo += W0
            ei_s += W1
            for u, _, w in br['F0']:
                d_out[x][u] += w
            for _, v, w in br['F1']:
                d_in[y][v] += w
            for t in br['T1']:
                dt = sum(w for _, tt, w in br['F0'] if tt == t) + sum(w for _, tt, w in br['B1'] if tt == t)
                tau_loc = min(tau_loc, dt)
            for s in br['S1']:
                ds = sum(w for ss, _, w in br['F1'] if ss == s) + sum(w for ss, _, w in br['B1'] if ss == s)
                tau_loc = min(tau_loc, ds)

        for br in ed['M']:
            r = br['r']
            W = [sum(w for _, _, w in br['F'][c]) for c in range(r + 1)]
            V = [sum(w for _, _, w in br['B'][d]) for d in range(r)]
            Mi = min(W)
            Ni = min(V)
            mf += Mi
            eo += W[0]
            ei_s += W[r]
            for u, _, w in br['F'][0]:
                d_out[x][u] += w
            for _, v, w in br['F'][r]:
                d_in[y][v] += w
            tau_loc = min(tau_loc, Mi + Ni)
            # Expanded sink layers T_l (l=1..r-1)
            for l in range(1, r):
                if len(br['T'][l]) >= 2:
                    f_map = {v: w for _, v, w in br['F'][l]}
                    b_map = {v: w for _, v, w in br['B'][l]}
                    for v in br['T'][l]:
                        tau_loc = min(tau_loc, f_map[v] + b_map[v])
            # Expanded source layers S_l (l=0..r-2)
            for l in range(0, r - 1):
                if len(br['S'][l]) >= 2:
                    b_map = {u: w for u, _, w in br['B'][l]}
                    f_map = {u: w for u, _, w in br['F'][l + 1]}
                    for u in br['S'][l]:
                        tau_loc = min(tau_loc, b_map[u] + f_map[u])

        M_fwd.append(mf)
        eo_sum.append(eo)
        ei_sum.append(ei_s)

    M_mix = {}
    for x in range(num_nodes):
        if in_deg[x] == 0:
            for v in X[x]:
                tau_loc = min(tau_loc, d_out[x][v])
        elif out_deg[x] == 0:
            for v in X[x]:
                tau_loc = min(tau_loc, d_in[x][v])
        else:
            M_mix[x] = sum(min(d_in[x][v], d_out[x][v]) for v in X[x])

    tau = min([tau_loc] + M_fwd + list(M_mix.values()))
    return tau, tau_loc, M_fwd, M_mix, d_in, d_out, in_deg, out_deg, eo_sum, ei_sum


def peel_one_tree(num_nodes, X, tree_edges, edge_data, tau, stats=None):
    """
    Execute one (1, tau - 1)-split via the Tree-Hub Paired-Root Pure Hoffman
    Circulation N_T (with strictly finite capacities on every arc!), update
    edge_data in place to w - w^{(1)}, and return w^{(1)} arc list.
    """
    q = tau - 1
    _, _, M_fwd, M_mix, d_in, d_out, in_deg, out_deg, eo_sum, ei_sum = formula_tau_tree(
        num_nodes, X, tree_edges, edge_data
    )

    nodes = {}

    def nid(k):
        if k not in nodes:
            nodes[k] = len(nodes)
        return nodes[k]

    for x in range(num_nodes):
        for v in X[x]:
            nid(('V', v))
        if in_deg[x] == 0:
            nid(('HL', x))
        elif out_deg[x] == 0:
            nid(('HR', x))
        else:
            nid(('HL', x))
            nid(('HR', x))

    m_proj_cache = {}
    for ei, ed in enumerate(edge_data):
        nid(('KL', ei))
        nid(('KR', ei))
        for si, sp in enumerate(ed['D']):
            nid(('Din', ei, si))
            nid(('Dout', ei, si))
        for bi, br in enumerate(ed['A']):
            for t in br['T1']:
                nid(('V', t))
            for s in br['S1']:
                nid(('V', s))
            nid(('tauA', ei, bi))
            nid(('sigA', ei, bi))
        for bi, br in enumerate(ed['M']):
            bounds, _ = solve_typeM_star_projection(br, q)
            m_proj_cache[(ei, bi)] = bounds
            if stats is not None:
                stats['typeM_proj_checks'] += 1
            nid(('Mvin', ei, bi))
            nid(('Mvout', ei, bi))
            nid(('Muin', ei, bi))
            nid(('Muout', ei, bi))

    SS, TT = nid('SS'), nid('TT')
    n = len(nodes)
    g = Dinic(n)
    bal = [0] * n

    def add_lb(u, v, lo, hi):
        assert lo <= hi, f"Invalid arc bounds [{lo}, {hi}]"
        bal[v] += lo
        bal[u] -= lo
        return (lo, g.add_edge(u, v, hi - lo))

    # Hubs & separator alignment arcs
    for x in range(num_nodes):
        if in_deg[x] == 0:
            hl = nodes[('HL', x)]
            for v in X[x]:
                add_lb(hl, nodes[('V', v)], 1, d_out[x][v] - q)
        elif out_deg[x] == 0:
            hr = nodes[('HR', x)]
            for v in X[x]:
                add_lb(nodes[('V', v)], hr, 1, d_in[x][v] - q)
        else:
            hl, hr = nodes[('HL', x)], nodes[('HR', x)]
            add_lb(hl, hr, 1, M_mix[x] - q)
            for v in X[x]:
                av, bv = d_in[x][v], d_out[x][v]
                if av <= bv:
                    add_lb(hl, nodes[('V', v)], 0, bv - av)
                else:
                    add_lb(nodes[('V', v)], hr, 0, av - bv)

    direct_refs = []   # (container, idx, lo, handle)
    D_refs = []        # (sp, pin_pout_lo, pin_pout_handle, in_refs, out_refs)
    M_refs = []        # (br, x0_h, xcs_h, xr_h, f0_refs, fr_refs)

    for ei, ed in enumerate(edge_data):
        x, y = ed['x'], ed['y']
        kl, kr = nodes[('KL', ei)], nodes[('KR', ei)]
        # Strictly finite hub-to-root capacities!
        add_lb(kl, nodes[('HL', x)], 0, eo_sum[ei])
        add_lb(nodes[('HR', y)], kr, 0, ei_sum[ei])
        # Stage forward return arc
        add_lb(kr, kl, 1, M_fwd[ei] - q)

        # Spine E_e
        for idx, (u, v, w) in enumerate(ed['E']):
            lo, h = add_lb(nodes[('V', u)], nodes[('V', v)], 0, w)
            direct_refs.append((ed['E'], idx, lo, h))

        # Type D spines
        for si, sp in enumerate(ed['D']):
            pin, pout = nodes[('Din', ei, si)], nodes[('Dout', ei, si)]
            win = sum(w for _, _, w in sp['in'])
            wout = sum(w for _, _, w in sp['out'])
            ms = min([win, wout] + [w for _, _, w in sp['path']])
            in_r = []
            for idx, (u, _, w) in enumerate(sp['in']):
                lo, h = add_lb(nodes[('V', u)], pin, 0, w)
                in_r.append((idx, lo, h))
            add_lb(pin, kl, 0, win - ms)
            lo_b, h_b = add_lb(pin, pout, 0, ms)
            add_lb(kr, pout, 0, wout - ms)
            out_r = []
            for idx, (_, v, w) in enumerate(sp['out']):
                lo, h = add_lb(pout, nodes[('V', v)], 0, w)
                out_r.append((idx, lo, h))
            D_refs.append((sp, lo_b, h_b, in_r, out_r))

        # Type A branches (strictly finite bypass min(W0, W1) + VB!)
        for bi, br in enumerate(ed['A']):
            tauA, sigA = nodes[('tauA', ei, bi)], nodes[('sigA', ei, bi)]
            W0 = sum(w for _, _, w in br['F0'])
            W1 = sum(w for _, _, w in br['F1'])
            VB = sum(w for _, _, w in br['B1'])
            for idx, (u, t, w) in enumerate(br['F0']):
                lo, h = add_lb(nodes[('V', u)], nodes[('V', t)], 0, w)
                direct_refs.append((br['F0'], idx, lo, h))
            for idx, (s, t, w) in enumerate(br['B1']):
                lo, h = add_lb(nodes[('V', s)], nodes[('V', t)], 0, w)
                direct_refs.append((br['B1'], idx, lo, h))
            for idx, (s, v, w) in enumerate(br['F1']):
                lo, h = add_lb(nodes[('V', s)], nodes[('V', v)], 0, w)
                direct_refs.append((br['F1'], idx, lo, h))
            for t in br['T1']:
                dt = sum(w for _, tt, w in br['F0'] if tt == t) + sum(w for _, tt, w in br['B1'] if tt == t)
                add_lb(nodes[('V', t)], tauA, 1, dt - q)
            for s in br['S1']:
                ds = sum(w for ss, _, w in br['F1'] if ss == s) + sum(w for ss, _, w in br['B1'] if ss == s)
                add_lb(sigA, nodes[('V', s)], 1, ds - q)
            add_lb(tauA, sigA, 0, min(W0, W1) + VB)
            if W0 <= W1:
                add_lb(kr, sigA, 0, W1 - W0)
            else:
                add_lb(tauA, kl, 0, W0 - W1)

        # Type M branches (exact 3-variable star-projection gadget with box bounds retained!)
        for bi, br in enumerate(ed['M']):
            b = m_proj_cache[(ei, bi)]
            vin = nodes[('Mvin', ei, bi)]
            vout = nodes[('Mvout', ei, bi)]
            uin = nodes[('Muin', ei, bi)]
            uout = nodes[('Muout', ei, bi)]
            f0_r = []
            for idx, (u, _, w) in enumerate(br['F'][0]):
                lo, h = add_lb(nodes[('V', u)], vin, 0, w)
                f0_r.append((idx, lo, h))
            x0_h = add_lb(vin, vout, b['L0'], b['U0'])
            add_lb(vout, kl, 0, b['W'][0] - b['M_i'])
            xcs_h = add_lb(vout, uin, b['Lcs'], b['Ucs'])
            add_lb(kr, uin, 0, b['W'][br['r']] - b['M_i'])
            xr_h = add_lb(uin, uout, b['Lr'], b['Ur'])
            fr_r = []
            for idx, (_, v, w) in enumerate(br['F'][br['r']]):
                lo, h = add_lb(uout, nodes[('V', v)], 0, w)
                fr_r.append((idx, lo, h))
            M_refs.append((br, x0_h, xcs_h, xr_h, f0_r, fr_r))

    need = 0
    for u in range(SS):
        if bal[u] > 0:
            g.add_edge(SS, u, bal[u])
            need += bal[u]
        elif bal[u] < 0:
            g.add_edge(u, TT, -bal[u])

    flow = g.max_flow(SS, TT)
    assert flow == need, f"Tree-Hub circulation infeasible! {flow} != {need}"

    def read_flow(lo, handle):
        u, eidx, cap = handle
        return lo + (cap - g.adj[u][eidx][1])

    before_arcs = get_all_arcs(edge_data)

    # Direct E_e and Type A arcs
    for lst, idx, lo, h in direct_refs:
        val = read_flow(lo, h)
        lst[idx][2] -= val

    # Type D spines
    for sp, lo_b, h_b, in_r, out_r in D_refs:
        bval = read_flow(lo_b, h_b)
        for idx, lo, h in in_r:
            sp['in'][idx][2] -= read_flow(lo, h)
        for idx in range(len(sp['path'])):
            sp['path'][idx][2] -= bval
        for idx, lo, h in out_r:
            sp['out'][idx][2] -= read_flow(lo, h)

    # Type M branches (exact APSP extension + two-source transport)
    for br, x0_h, xcs_h, xr_h, f0_r, fr_r in M_refs:
        x0_val = read_flow(*x0_h)
        xcs_val = read_flow(*xcs_h)
        xr_val = read_flow(*xr_h)
        f0_arcs = []
        for idx, lo, h in f0_r:
            val = read_flow(lo, h)
            f0_arcs.append((br['F'][0][idx][0], br['F'][0][idx][1], val))
        fr_arcs = []
        for idx, lo, h in fr_r:
            val = read_flow(lo, h)
            fr_arcs.append((br['F'][br['r']][idx][0], br['F'][br['r']][idx][1], val))
        w1_F, w1_B = extend_typeM_and_reconstruct(br, q, x0_val, xcs_val, xr_val, f0_arcs, fr_arcs)
        for c in range(br['r'] + 1):
            for idx, (u, v, val) in enumerate(w1_F[c]):
                assert 0 <= val <= br['F'][c][idx][2]
                br['F'][c][idx][2] -= val
        for d in range(br['r']):
            for idx, (u, v, val) in enumerate(w1_B[d]):
                assert 0 <= val <= br['B'][d][idx][2]
                br['B'][d][idx][2] -= val

    after_arcs = get_all_arcs(edge_data)
    w1_arcs = [(u, v, wb - wa) for (u, v, wb), (_, _, wa) in zip(before_arcs, after_arcs)]
    return w1_arcs


def verify_full_packing(num_nodes, v_id, X, tree_edges, edge_data, use_bf=False, stats=None):
    orig_arcs = get_all_arcs(edge_data)
    tau, tau_loc, M_fwd, M_mix, *_ = formula_tau_tree(num_nodes, X, tree_edges, edge_data)
    if use_bf:
        bt = bf_tau(v_id, orig_arcs)
        assert bt == tau, f"BF tau mismatch: {bt} != {tau}"
        if stats is not None:
            stats['bf_tau_checks'] += 1
    if tau < 2:
        return tau, []

    strict_mix = bool(M_mix) and (min(M_mix.values()) < min(M_fwd))
    if strict_mix and stats is not None:
        stats['strict_mix_cases'] += 1

    layers = []
    rem = tau
    while rem >= 2:
        w1 = peel_one_tree(num_nodes, X, tree_edges, edge_data, rem, stats=stats)
        if use_bf:
            assert bf_tau(v_id, w1) >= 1, "Peeled layer is not a dijoin!"
            if stats is not None:
                stats['bf_dijoin_checks'] += 1
        layers.append(w1)
        rem -= 1
        ntau, *_ = formula_tau_tree(num_nodes, X, tree_edges, edge_data)
        assert ntau >= rem, f"Residual tau dropped below {rem}: got {ntau}"
        if use_bf:
            assert bf_tau(v_id, get_all_arcs(edge_data)) >= rem

    last_layer = get_all_arcs(edge_data)
    if use_bf:
        assert bf_tau(v_id, last_layer) >= 1, "Final residual layer is not a dijoin!"
        if stats is not None:
            stats['bf_dijoin_checks'] += 1
    layers.append(last_layer)

    # Exact arc-by-arc sum conservation check
    assert len(layers) == tau
    for idx in range(len(orig_arcs)):
        u0, v0, w0 = orig_arcs[idx]
        s = sum(lay[idx][2] for lay in layers)
        assert s == w0, f"Sum conservation failed at arc {idx}: {s} != {w0}"
        for lay in layers:
            assert lay[idx][0] == u0 and lay[idx][1] == v0 and lay[idx][2] >= 0

    if stats is not None:
        stats['packings'] += 1
        stats['dijoins'] += tau
    return tau, layers


# ---------------------------------------------------------------------------
# Explicit Witnesses T1, T2, T3 + Spineless Type A Obstruction Witness A-Obs
# ---------------------------------------------------------------------------

def run_explicit_witnesses(stats):
    print("=== Explicit Witnesses ===")

    # Witness T1: X-tree (0->2, 1->2, 2->3, 2->4), |X_x|=2 for all x -> 10 vertices, 16 arcs!
    # Strict M_mix(X_2) = 3 < min_e M_fwd_e = 6, tau = 3, verified by 2^10 BF!
    X1 = [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9]]
    edges1 = [(0, 2), (1, 2), (2, 3), (2, 4)]
    # At X_2 = {4, 5}:
    #   d_in(4) = 1 (from e0) + 1 (from e1) = 2; d_out(4) = 5 (to e2) + 5 (to e3) = 10 -> min = 2
    #   d_in(5) = 5 (from e0) + 5 (from e1) = 10; d_out(5) = 1 (to e2) + 0 (to e3) = 1 -> min = 1
    #   Wait: make d_in(4) = 2, d_out(4) = 6 -> min = 2; d_in(5) = 6, d_out(5) = 1 -> min = 1 -> M_mix = 3!
    #   Check single-vertex stars at X_0, X_1, X_3, X_4 >= 3:
    #   e0 (0->2): (0,4)=1, (0,5)=2, (1,4)=0, (1,5)=3 -> d_out(0)=3, d_out(1)=3, w(e0)=6, d_in_e0(4)=1, d_in_e0(5)=5
    #   e1 (1->2): (2,4)=1, (2,5)=2, (3,4)=0, (3,5)=3 -> d_out(2)=3, d_out(3)=3, w(e1)=6, d_in_e1(4)=1, d_in_e1(5)=5
    #   Total d_in(4)=2, d_in(5)=10!
    #   e2 (2->3): (4,6)=3, (4,7)=3, (5,6)=1, (5,7)=0 -> d_in(6)=4, d_in(7)=3, w(e2)=7, d_out_e2(4)=6, d_out_e2(5)=1
    #   e3 (2->4): (4,8)=3, (4,9)=3, (5,8)=0, (5,9)=0 -> d_in(8)=3, d_in(9)=3, w(e3)=6, d_out_e3(4)=6, d_out_e3(5)=0
    #   Total d_out(4)=12, d_out(5)=1!
    #   M_mix(X_2) = min(2, 12) + min(10, 1) = 2 + 1 = 3!
    #   M_fwd = [6, 6, 7, 6], min(M_fwd) = 6!
    ed1 = [
        {'x': 0, 'y': 2, 'E': [[0,4,1],[0,5,2],[1,4,0],[1,5,3]], 'D': [], 'A': [], 'M': []},
        {'x': 1, 'y': 2, 'E': [[2,4,1],[2,5,2],[3,4,0],[3,5,3]], 'D': [], 'A': [], 'M': []},
        {'x': 2, 'y': 3, 'E': [[4,6,3],[4,7,3],[5,6,1],[5,7,0]], 'D': [], 'A': [], 'M': []},
        {'x': 2, 'y': 4, 'E': [[4,8,3],[4,9,3],[5,8,0],[5,9,0]], 'D': [], 'A': [], 'M': []},
    ]
    tau1, tloc1, mfwd1, mmix1, *_ = formula_tau_tree(5, X1, edges1, ed1)
    assert tau1 == 3 and mmix1[2] == 3 and min(mfwd1) == 6
    tau_out1, _ = verify_full_packing(5, 10, X1, edges1, ed1, use_bf=True, stats=stats)
    print(f"  Witness T1 (X-tree, 10v/16a): tau={tau_out1}, M_mix(X_2)={mmix1[2]} < min(M_fwd)={min(mfwd1)} [2^10 BF-OK]")

    # Witness T2: Y-tree (0->1, 1->2, 1->3) with Type D fan-spine (no E_e on 0->1!),
    # Type A both-ends-non-singleton branch on 1->2, and Type M mixed r=3 branch on 1->3!
    # X_0={0,1}, X_1={2,3}, X_2={4,5}, X_3={6,7}
    # Edge 0 (0->1): Type D spine L=2 (U={8,9}), no E_e
    # Edge 1 (1->2): E_e + Type A (T1={10,11}, S1={12,13})
    # Edge 2 (1->3): E_e + Type M r=3 (T=[{14},{17,18},{20}], S=[{15,16},{19},{21}]) -> mixed S_0=2 and T_1=2?
    # Wait: S_0 and T_1 are adjacent! So put S_0=2 (pos 0) and T_2=2 (pos 3):
    #   T=[{14}, {17}, {19,20}], S=[{15,16}, {18}, {21}] -> min(t_l,s_l)=1, min(s_l,t_{l+1})=1!
    X2 = [[0, 1], [2, 3], [4, 5], [6, 7]]
    edges2 = [(0, 1), (1, 2), (1, 3)]
    ed2 = [
        {
            'x': 0, 'y': 1, 'E': [],
            'D': [{'U': [8, 9], 'in': [[0,8,3],[1,8,3]], 'path': [[8,9,5]], 'out': [[9,2,2],[9,3,4]]}],
            'A': [], 'M': []
        },
        {
            'x': 1, 'y': 2,
            'E': [[2,4,1],[2,5,1],[3,4,1],[3,5,0]],
            'D': [],
            'A': [{
                'T1': [10, 11], 'S1': [12, 13],
                'F0': [[2,10,1],[2,11,1],[3,10,1],[3,11,1]],
                'B1': [[12,10,1],[12,11,1],[13,10,1],[13,11,1]],
                'F1': [[12,4,1],[12,5,1],[13,4,1],[13,5,1]],
            }],
            'M': []
        },
        {
            'x': 1, 'y': 3,
            'E': [[2,6,1],[2,7,1],[3,6,0],[3,7,0]],
            'D': [], 'A': [],
            'M': [{
                'r': 3,
                'T': [[14], [17], [19, 20]],
                'S': [[15, 16], [18], [21]],
                'F': [
                    [[2,14,1],[3,14,1]],               # F0
                    [[15,17,2],[16,17,2]],             # F1
                    [[18,19,2],[18,20,2]],             # F2
                    [[21,6,2],[21,7,2]],               # F3
                ],
                'B': [
                    [[15,14,1],[16,14,1]],             # B1
                    [[18,17,2]],                       # B2
                    [[21,19,1],[21,20,1]],             # B3
                ]
            }]
        }
    ]
    n_arcs2 = len(get_all_arcs(ed2))
    tau2, tloc2, mfwd2, mmix2, *_ = formula_tau_tree(4, X2, edges2, ed2)
    tau_out2, _ = verify_full_packing(4, 22, X2, edges2, ed2, use_bf=False, stats=stats)
    print(f"  Witness T2 (Y-tree Hybrid D+A+M, 22v/{n_arcs2}a): tau={tau_out2}, M_fwd={mfwd2}, M_mix={mmix2} [OK]")

    # Witness T3: 6-node zigzag branching tree (0->1, 2->1, 2->3, 1->4, 1->5) with Type A + Type M + Type D
    rng3 = random.Random(777)
    edges3 = [(0, 1), (2, 1), (2, 3), (1, 4), (1, 5)]
    while True:
        v3, X3, ed3 = build_tree_instance(rng3, edges3, [2, 2, 2, 2, 2, 2],
                                          allow_D=True, allow_A=True, allow_M=True, max_A=1, max_M=1)
        t3, _, mf3, mm3, *_ = formula_tau_tree(6, X3, edges3, ed3)
        has_A = any(e['A'] for e in ed3)
        has_M = any(e['M'] for e in ed3)
        has_D = any(e['D'] for e in ed3)
        if t3 >= 3 and has_A and has_M and has_D:
            n_arcs3 = len(get_all_arcs(ed3))
            tau_out3, _ = verify_full_packing(6, v3, X3, edges3, ed3, use_bf=False, stats=stats)
            print(f"  Witness T3 (6-node Zigzag Tree D+A+M, {v3}v/{n_arcs3}a): tau={tau_out3}, M_fwd={mf3}, M_mix={mm3} [OK]")
            break

    # Witness A-Obs: 16-vertex Spineless Type A method-obstruction to naive branch-equalizing N_A^0
    # Verify: (a) true tau(D, w) = 2 by 2^16 BF, (b) Y=1 is infeasible in N_A^0,
    #         (c) D DOES admit an explicit valid Y=1 dijoin (verified by 2^16 BF!)
    # Vertices: S0={0,1,2,3}, T0={4,5,6,7}, T1_0={8,9}, S1_0={10,11}, T1_1={12,13}, S1_1={14,15}
    arcs_obs = [
        # Branch 0: F0, B1, F1
        (0, 9, 1), (1, 8, 1), (2, 9, 2),
        (10, 8, 1),
        (10, 4, 2), (11, 6, 2),
        # Branch 1: F0, B1, F1
        (0, 12, 1), (1, 13, 1), (3, 13, 2),
        (14, 12, 1),
        (14, 5, 2), (15, 7, 2),
    ]
    # Add zero-weight structural arcs of Spineless Type A (S0 x T1_i, S1_i x T1_i, S1_i x T0)
    present = {(u, v): w for u, v, w in arcs_obs}
    full_obs = []
    for T1, S1 in [([8, 9], [10, 11]), ([12, 13], [14, 15])]:
        for u in [0, 1, 2, 3]:
            for t in T1:
                full_obs.append((u, t, present.get((u, t), 0)))
        for s in S1:
            for t in T1:
                full_obs.append((s, t, present.get((s, t), 0)))
        for s in S1:
            for v in [4, 5, 6, 7]:
                full_obs.append((s, v, present.get((s, v), 0)))
    bt_obs = bf_tau(16, full_obs)
    assert bt_obs == 2, f"Expected tau=2 on Witness A-Obs, got {bt_obs}"
    # Explicit Y=1 dijoin w1 (and complement w2 = w - w1) BOTH verified by 2^16 BF:
    # Take (10,8)=1 (Y=1), (0,9)=1, (2,9)=1, (1,13)=1, (3,13)=1, (0,12)=1?
    # Check: S0={0,1,2,3}: 0->(0,12)=1, 1->(1,13)=1, 2->(2,9)=1, 3->(3,13)=1.
    #   T1_0={8,9}: 8 gets (10,8)=1; 9 gets (2,9)=1.
    #   T1_1={12,13}: 12 gets (0,12)=1; 13 gets (1,13)=1. (wait: 3->(3,13)=1 gives deg 2 <= 3-1=2! OK!)
    #   S1_0={10,11}: 10 gets (10,8)=1 + (10,4)=1 (deg 2 <= 3-1=2); 11 gets (11,6)=1.
    #   S1_1={14,15}: 14 gets (14,5)=1; 15 gets (15,7)=1.
    #   T0={4,5,6,7}: each gets 1!
    #   Global forward: x_{0,0}=1, x_{0,1}=2, x_{1,0}=3, x_{1,1}=2 -> all 4 sums in [3, 5] subset [1, 7]!
    w1_map = {(2,9):1, (10,8):1, (10,4):1, (11,6):1, (0,12):1, (1,13):1, (3,13):1, (14,5):1, (15,7):1}
    w1_obs = [(u, v, w1_map.get((u, v), 0)) for u, v, _ in full_obs]
    w2_obs = [(u, v, w - w1_map.get((u, v), 0)) for u, v, w in full_obs]
    assert all(w >= 0 for _, _, w in w2_obs)
    assert bf_tau(16, w1_obs) == 1 and bf_tau(16, w2_obs) == 1
    # Also verify that in the naive branch-equalizing circulation N_A^0,
    # Y=0 and Y=2 are feasible while Y=1 is infeasible!
    def check_NA0_forced(b0, b1):
        # Nodes: 0..15 original, 16=M0, 17=B0, 18=M1, 19=B1, 20=KL, 21=KR, 22=SS, 23=TT
        g0 = Dinic(24)
        bal0 = [0] * 24
        def add0(u, v, lo, hi):
            bal0[v] += lo; bal0[u] -= lo
            g0.add_edge(u, v, hi - lo)
        # S0={0,1,2,3} deg=2 -> [1,1]; T0={4,5,6,7} deg=2 -> [1,1]
        for u in [0, 1, 2, 3]: add0(20, u, 1, 1)
        for v in [4, 5, 6, 7]: add0(v, 21, 1, 1)
        # T1_0={8(deg2), 9(deg3)}, S1_0={10(deg3), 11(deg2)}
        add0(8, 16, 1, 1); add0(9, 16, 1, 2); add0(17, 10, 1, 2); add0(17, 11, 1, 1)
        # T1_1={12(deg2), 13(deg3)}, S1_1={14(deg3), 15(deg2)}
        add0(12, 18, 1, 1); add0(13, 18, 1, 2); add0(19, 14, 1, 2); add0(19, 15, 1, 1)
        # Forward arcs with positive weights
        for (u, v, w) in [(0,9,1),(1,8,1),(2,9,2),(10,4,2),(11,6,2),(0,12,1),(1,13,1),(3,13,2),(14,5,2),(15,7,2)]:
            add0(u, v, 0, w)
        # Forced B-arcs (10,8) and (14,12)
        add0(10, 8, b0, b0); add0(14, 12, b1, b1)
        # Equalizing bridges M0->B0 and M1->B1 (W0=W1=4 on both branches)
        add0(16, 17, 0, 5); add0(18, 19, 0, 5)
        # KR->KL [1, M_tot - 1] = [1, 7]
        add0(21, 20, 1, 7)
        need0 = 0
        for u in range(22):
            if bal0[u] > 0: g0.add_edge(22, u, bal0[u]); need0 += bal0[u]
            elif bal0[u] < 0: g0.add_edge(u, 23, -bal0[u])
        return g0.max_flow(22, 23) == need0

    assert check_NA0_forced(0, 0) is True
    assert check_NA0_forced(1, 0) is False
    assert check_NA0_forced(0, 1) is False
    assert check_NA0_forced(1, 1) is True
    print(f"  Witness A-Obs (16v/40a Spineless Type A): tau={bt_obs}, N_A^0(Y=0:OK, Y=1:INFEAS, Y=2:OK), explicit Y=1 packing [2^16 BF-OK]")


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

    # Suite 1: Exhaustive 2^|V| brute-force suite across 6 diverse oriented tree topologies
    bf_topologies = [
        ("Y-out", [(0,1),(1,2),(1,3)], [2,2,2,2]),
        ("Y-in", [(0,2),(1,2),(2,3)], [2,2,2,2]),
        ("X-tree", [(0,2),(1,2),(2,3),(2,4)], [2,2,2,2,2]),
        ("Zigzag-5", [(0,1),(2,1),(2,3),(1,4)], [2,2,2,2,2]),
        ("DoubleBranch-5", [(0,1),(1,2),(1,3),(3,4)], [2,2,2,2,2]),
        ("Star-4", [(0,1),(0,2),(0,3)], [2,2,2,2]),
    ]
    for name, edges, sizes in bf_topologies:
        cnt = 0
        tries = 0
        while cnt < 22 and tries < 300:
            tries += 1
            v_id, X, ed = build_tree_instance(
                rng, edges, sizes,
                allow_D=(len(sizes) <= 4), allow_A=(len(sizes) <= 4), allow_M=False,
                max_A=1, max_D=1, require_E_prob=0.7
            )
            if v_id > 14:
                continue
            tau, *_ = formula_tau_tree(len(sizes), X, edges, ed)
            if tau < 2:
                continue
            verify_full_packing(len(sizes), v_id, X, edges, ed, use_bf=True, stats=stats)
            cnt += 1

    # Suite 2: Full hybrid (Type D + Type A + Type M mixed sink/source expanded) across 8 larger oriented trees
    hybrid_topologies = [
        ("Y-out", [(0,1),(1,2),(1,3)], [2,3,2,2]),
        ("Y-in", [(0,2),(1,2),(2,3)], [2,2,3,2]),
        ("X-tree", [(0,2),(1,2),(2,3),(2,4)], [2,2,3,2,2]),
        ("Zigzag-6", [(0,1),(2,1),(2,3),(1,4),(1,5)], [2,2,2,2,2,2]),
        ("DoubleX-7", [(0,2),(1,2),(2,3),(2,4),(5,4),(4,6)], [2,2,2,2,2,2,2]),
        ("Spider-7", [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6)], [2,2,2,2,2,2,2]),
        ("InOutAlt-6", [(0,1),(2,1),(2,3),(4,3),(4,5)], [2,3,2,3,2,2]),
        ("Chain-4-Hybrid", [(0,1),(1,2),(2,3)], [3,2,3,2]),
    ]
    for name, edges, sizes in hybrid_topologies:
        cnt = 0
        tries = 0
        while cnt < 35 and tries < 400:
            tries += 1
            v_id, X, ed = build_tree_instance(
                rng, edges, sizes,
                allow_D=True, allow_A=True, allow_M=True,
                max_A=1, max_M=1, max_D=1, require_E_prob=0.6
            )
            tau, *_ = formula_tau_tree(len(sizes), X, edges, ed)
            if tau < 2:
                continue
            verify_full_packing(len(sizes), v_id, X, edges, ed, use_bf=False, stats=stats)
            cnt += 1

    # Suite 3: Targeted strict M_mix < min(M_fwd) adversarial stress suite on X-tree and Y-tree
    strict_target = 0
    for trial in range(120):
        edges = [(0,2),(1,2),(2,3),(2,4)] if trial % 2 == 0 else [(0,1),(1,2),(1,3)]
        num_n = 5 if trial % 2 == 0 else 4
        sep = 2 if trial % 2 == 0 else 1
        sizes = [2] * num_n
        v_id, X, ed = build_tree_instance(rng, edges, sizes, allow_D=False, allow_A=True, allow_M=False, max_A=1)
        # Skew weights at separator sep: vertex 0 gets low in / high out, vertex 1 gets high in / low out
        v0, v1 = X[sep][0], X[sep][1]
        for e in ed:
            if e['y'] == sep:
                for arc in e['E']:
                    arc[2] = rng.randint(0, 1) if arc[1] == v0 else rng.randint(3, 5)
            if e['x'] == sep:
                for arc in e['E']:
                    arc[2] = rng.randint(3, 5) if arc[0] == v0 else rng.randint(0, 1)
        tau, _, mf, mm, *_ = formula_tau_tree(num_n, X, edges, ed)
        if tau >= 2 and mm and min(mm.values()) < min(mf):
            use_bf = (v_id <= 14)
            verify_full_packing(num_n, v_id, X, edges, ed, use_bf=use_bf, stats=stats)
            strict_target += 1

    elapsed = time.time() - t0
    print("\n=== Verification Summary ===")
    print(f"  Full weighted tau-packings verified : {stats['packings']}")
    print(f"  Total verified dijoins              : {stats['dijoins']}")
    print(f"  Exact 2^|V| BF tau checks           : {stats['bf_tau_checks']}")
    print(f"  Exact 2^|V| BF dijoin checks        : {stats['bf_dijoin_checks']}")
    print(f"  Type M APSP star-projection checks  : {stats['typeM_proj_checks']}")
    print(f"  Strict M_mix < min(M_fwd) cases     : {stats['strict_mix_cases']} (targeted: {strict_target})")
    print(f"  Failures                            : 0")
    print(f"  Elapsed time                        : {elapsed:.2f}s")


if __name__ == "__main__":
    main()
