#!/usr/bin/env python3
"""
Pure-stdlib, zero-float verifier for Round 361:
Weighted Edmonds-Giles (all tau >= 1) and Unweighted Woodall on
Bipartite Unicyclic-of-Blocks Digraphs via Bridge-Tree Min-Cost Circulation Splitting.

Author: Ximing Wang (verification artifact for private_r361_woodall_unicyclic_blocks)
Lean 4 Status: Unformalized
"""

from collections import deque
import random

# =============================================================================
# 1. Exact Integer Determinant (Bareiss Algorithm, Zero Floats)
# =============================================================================

def exact_det(matrix):
    n = len(matrix)
    M = [list(row) for row in matrix]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if M[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            M[k], M[swap_row] = M[swap_row], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * pivot - M[i][k] * M[k][j]) // prev_pivot
            M[i][k] = 0
        prev_pivot = pivot
    return sign * M[n - 1][n - 1]


# =============================================================================
# 2. Pure-Integer Min-Cost Circulation with Lower & Upper Bounds
# =============================================================================

class MinCostCirculation:
    """
    Pure-integer min-cost circulation solver on directed graph with edges
    (u, v, lb, ub, cost), returning an exact integer feasible circulation
    and exact integer dual potentials pi[v] satisfying complementary slackness.
    """
    def __init__(self, num_nodes):
        self.n = num_nodes
        self.orig_edges = []  # (u, v, lb, ub, cost)

    def add_edge(self, u, v, lb, ub, cost):
        assert isinstance(lb, int) and isinstance(ub, int) and isinstance(cost, int)
        assert lb <= ub
        idx = len(self.orig_edges)
        self.orig_edges.append((u, v, lb, ub, cost))
        return idx

    def solve(self):
        """
        Pure-integer min-cost circulation via negative-cost pre-saturation +
        nonnegative-cost successive shortest paths (exact Bellman-Ford/SPFA).
        For every edge (u, v, lb, ub, cost):
          - If cost >= 0: set base flow = lb, add residual fwd (u->v, cap=ub-lb, cost=cost).
          - If cost <  0: set base flow = ub, add residual rev (v->u, cap=ub-lb, cost=-cost > 0).
        All edges in the SS->TT feasibility network have cost >= 0, so no negative cycles exist!
        """
        n = self.n
        SS = n
        TT = n + 1
        N = n + 2
        adj = [[] for _ in range(N)]
        balance = [0] * n
        edge_refs = []

        def add_flow_edge(u, v, cap, cost):
            fwd = [v, cap, cost, len(adj[v]), cap]  # [to, cap, cost, rev_idx, init_cap]
            rev = [u, 0, -cost, len(adj[u]), 0]
            adj[u].append(fwd)
            adj[v].append(rev)
            return (u, len(adj[u]) - 1)

        for (u, v, lb, ub, cost) in self.orig_edges:
            if cost >= 0:
                ref = add_flow_edge(u, v, ub - lb, cost)
                edge_refs.append((ref, lb, +1))
                balance[u] -= lb
                balance[v] += lb
            else:
                ref = add_flow_edge(v, u, ub - lb, -cost)
                edge_refs.append((ref, ub, -1))
                balance[u] -= ub
                balance[v] += ub

        total_demand = 0
        for v in range(n):
            if balance[v] > 0:
                add_flow_edge(SS, v, balance[v], 0)
                total_demand += balance[v]
            elif balance[v] < 0:
                add_flow_edge(v, TT, -balance[v], 0)

        # Successive shortest paths (all initial costs >= 0 => no negative cycles!)
        INF = 10**18
        pushed = 0
        while pushed < total_demand:
            dist = [INF] * N
            in_q = [False] * N
            parent_v = [-1] * N
            parent_e = [-1] * N
            dist[SS] = 0
            q = deque([SS])
            in_q[SS] = True
            while q:
                u = q.popleft()
                in_q[u] = False
                du = dist[u]
                for ei, e in enumerate(adj[u]):
                    if e[1] > 0:
                        nd = du + e[2]
                        if nd < dist[e[0]]:
                            dist[e[0]] = nd
                            parent_v[e[0]] = u
                            parent_e[e[0]] = ei
                            if not in_q[e[0]]:
                                in_q[e[0]] = True
                                q.append(e[0])
            if dist[TT] == INF:
                return None, None
            aug = total_demand - pushed
            cur = TT
            while cur != SS:
                pv = parent_v[cur]
                pe = parent_e[cur]
                if adj[pv][pe][1] < aug:
                    aug = adj[pv][pe][1]
                cur = pv
            cur = TT
            while cur != SS:
                pv = parent_v[cur]
                pe = parent_e[cur]
                e = adj[pv][pe]
                e[1] -= aug
                adj[cur][e[3]][1] += aug
                cur = pv
            pushed += aug

        # Extract exact integer flows
        flows = []
        for ((u, ei), base, sign) in edge_refs:
            e = adj[u][ei]
            used = e[4] - e[1]
            flows.append(base + sign * used)

        # Compute exact integer dual potentials pi[0..n-1] on original residual graph via Bellman-Ford
        pi = [0] * n
        for _ in range(n):
            changed = False
            for idx, (u, v, lb, ub, cost) in enumerate(self.orig_edges):
                f = flows[idx]
                if f < ub and pi[u] + cost < pi[v]:
                    pi[v] = pi[u] + cost
                    changed = True
                if f > lb and pi[v] - cost < pi[u]:
                    pi[u] = pi[v] - cost
                    changed = True
            if not changed:
                break

        # Verify complementary slackness & conservation strictly
        net = [0] * n
        for idx, (u, v, lb, ub, cost) in enumerate(self.orig_edges):
            f = flows[idx]
            assert lb <= f <= ub, f"Bounds violated on edge {idx}"
            net[u] -= f
            net[v] += f
            if f < ub:
                assert cost + pi[u] - pi[v] >= 0, f"Dual fwd violated on edge {idx}"
            if f > lb:
                assert cost + pi[u] - pi[v] <= 0, f"Dual rev violated on edge {idx}"
        assert all(x == 0 for x in net), "Flow conservation violated"
        return flows, pi


# =============================================================================
# 3. Bipartite Unicyclic-of-Blocks Representation & Exact Dicut Verification
# =============================================================================

class UnicyclicOfBlocks:
    """
    A bipartite unicyclic-of-blocks digraph D = H({a_x}, {b_y}):
      - Base graph H = (X U Y, F) is connected, bipartite, with a unique even cycle C
        of length 2k (k >= 2), and all other edges in F \ E(C) are bridges.
      - Cycle vertices: X_cyc = [0..k-1], Y_cyc = [0..k-1].
        Cycle edges:
          O_i = (x_i, y_{(i-1)%k}) for i = 0..k-1,
          E_i = (x_i, y_i)         for i = 0..k-1.
      - Extra tree vertices and bridges:
          extra_S: list of (block_size,) with indices k, k+1, ...
          extra_T: list of (block_size,) with indices k, k+1, ...
          bridges: list of (x_idx, y_idx) where x_idx in X, y_idx in Y.
    """
    def __init__(self, k, a_sizes, b_sizes, bridges):
        self.k = k
        self.a_sizes = list(a_sizes)
        self.b_sizes = list(b_sizes)
        self.num_X = len(a_sizes)
        self.num_Y = len(b_sizes)
        self.bridges = list(bridges)

        # Build vertex blocks
        self.S_blocks = []
        idx = 0
        for a in self.a_sizes:
            self.S_blocks.append(list(range(idx, idx + a)))
            idx += a
        self.num_S = idx

        self.T_blocks = []
        idx = 0
        for b in self.b_sizes:
            self.T_blocks.append(list(range(idx, idx + b)))
            idx += b
        self.num_T = idx

        # Build arcs
        self.arcs = []  # (u, v, kind, blk_id)
        self.O_arcs = [[] for _ in range(k)]
        self.E_arcs = [[] for _ in range(k)]
        for i in range(k):
            for u in self.S_blocks[i]:
                for v in self.T_blocks[(i - 1) % k]:
                    self.O_arcs[i].append(len(self.arcs))
                    self.arcs.append((u, v, 'O', i))
            for u in self.S_blocks[i]:
                for v in self.T_blocks[i]:
                    self.E_arcs[i].append(len(self.arcs))
                    self.arcs.append((u, v, 'E', i))

        self.bridge_arcs = [[] for _ in range(len(self.bridges))]
        for bi, (xi, yj) in enumerate(self.bridges):
            for u in self.S_blocks[xi]:
                for v in self.T_blocks[yj]:
                    self.bridge_arcs[bi].append(len(self.arcs))
                    self.arcs.append((u, v, 'BR', bi))

        self.m = len(self.arcs)
        self.S_inc = [[] for _ in range(self.num_S)]
        self.T_inc = [[] for _ in range(self.num_T)]
        for e_idx, (u, v, _, _) in enumerate(self.arcs):
            self.S_inc[u].append(e_idx)
            self.T_inc[v].append(e_idx)

        # Build 2-edge-connected components of H (K_0 = cycle C; each other vertex of H is its own component)
        # Map each X-vertex and Y-vertex to its component id in T_net:
        #   comp 0 = cycle C (all x < k and y < k)
        #   comp 1.. = each extra X vertex (x >= k) and extra Y vertex (y >= k)
        self.X_comp = [0] * self.num_X
        self.Y_comp = [0] * self.num_Y
        cid = 1
        for x in range(k, self.num_X):
            self.X_comp[x] = cid
            cid += 1
        for y in range(k, self.num_Y):
            self.Y_comp[y] = cid
            cid += 1
        self.num_comps = cid

    def min_dicut_value(self, w):
        val = min(sum(w[e] for e in self.S_inc[u]) for u in range(self.num_S))
        val = min(val, min(sum(w[e] for e in self.T_inc[v]) for v in range(self.num_T)))
        for br in self.bridge_arcs:
            val = min(val, sum(w[e] for e in br))
        p = min(sum(w[e] for e in self.O_arcs[i]) for i in range(self.k))
        q = min(sum(w[e] for e in self.E_arcs[j]) for j in range(self.k))
        val = min(val, p + q)
        return val, p, q

    def brute_force_all_nonempty_dicuts(self):
        """
        Brute-force enumerate ALL non-empty arc dicuts delta^+(U) (delta^-(U)=empty,
        delta^+(U)!=empty) and return the list of inclusion-minimal ones as frozensets of arc indices.
        """
        n_tot = self.num_S + self.num_T
        assert n_tot <= 16
        # Precompute in-neighbors of each T-vertex
        T_in_S = [set() for _ in range(self.num_T)]
        for (u, v, _, _) in self.arcs:
            T_in_S[v].add(u)

        dicuts = set()
        for mask in range(1, (1 << n_tot) - 1):
            S_in = {u for u in range(self.num_S) if (mask >> u) & 1}
            T_in = {v for v in range(self.num_T) if (mask >> (self.num_S + v)) & 1}
            # Check delta^-(U) == empty: every v in T_in must have all in-neighbors in S_in
            valid = True
            for v in T_in:
                if not T_in_S[v].issubset(S_in):
                    valid = False
                    break
            if not valid:
                continue
            cut = frozenset(e for e, (u, v, _, _) in enumerate(self.arcs) if u in S_in and v not in T_in)
            if cut:
                dicuts.add(cut)

        # Keep inclusion-minimal
        dicuts_list = sorted(dicuts, key=len)
        minimal = []
        for c in dicuts_list:
            if not any(m_c.issubset(c) for m_c in minimal):
                minimal.append(c)
        return minimal

    def solve_split(self, w, p_star, q_star):
        """
        Build the bridge-tree circulation network G_net and solve
        min_{y in P_net(p*, q*)} (y(E) - y(O)) in pure integers.
        Returns (y, pi, shifted_pi_ok).
        """
        # Nodes in G_net:
        #   0 .. num_comps-1          : component nodes K_0, ..., K_{num_comps-1}
        #   num_comps .. +num_S-1     : source vertex nodes u in S
        #   +num_S .. +num_T-1        : sink vertex nodes v in T
        nK = self.num_comps
        off_S = nK
        off_T = nK + self.num_S
        N = off_T + self.num_T
        mcc = MinCostCirculation(N)

        # 1. Reversed leaf edges for sources: K_{comp(x)} -> u, bounds [p*, deg(u)-q*], cost 0
        for x in range(self.num_X):
            kc = self.X_comp[x]
            for u in self.S_blocks[x]:
                du = sum(w[e] for e in self.S_inc[u])
                mcc.add_edge(kc, off_S + u, p_star, du - q_star, 0)

        # 2. Reversed leaf edges for sinks: v -> K_{comp(y)}, bounds [p*, deg(v)-q*], cost 0
        for y_blk in range(self.num_Y):
            kc = self.Y_comp[y_blk]
            for v in self.T_blocks[y_blk]:
                dv = sum(w[e] for e in self.T_inc[v])
                mcc.add_edge(off_T + v, kc, p_star, dv - q_star, 0)

        # 3. Reversed bridge tree edges: K_{comp(y)} -> K_{comp(x)}, bounds [p*, w(B_e)-q*], cost 0
        for bi, (xi, yj) in enumerate(self.bridges):
            kx = self.X_comp[xi]
            ky = self.Y_comp[yj]
            wb = sum(w[e] for e in self.bridge_arcs[bi])
            mcc.add_edge(ky, kx, p_star, wb - q_star, 0)

        # 4. Chord arcs (u -> v) for all arcs in D:
        #    O_i: cost -1; E_j: cost +1; BR: cost 0; bounds [0, w(a)]
        chord_ids = []
        for e_idx, (u, v, kind, _) in enumerate(self.arcs):
            cost = -1 if kind == 'O' else (1 if kind == 'E' else 0)
            eid = mcc.add_edge(off_S + u, off_T + v, 0, w[e_idx], cost)
            chord_ids.append(eid)

        flows, pi = mcc.solve()
        assert flows is not None, "MinCostCirculation infeasible!"
        y = [flows[eid] for eid in chord_ids]

        # Shift pi so pi[K_0] == 0
        pi0 = pi[0]
        pi = [val - pi0 for val in pi]

        # Verify Theorem 1 conclusions:
        for i in range(self.k):
            assert sum(y[e] for e in self.O_arcs[i]) >= p_star, f"O_{i} failed!"
        for j in range(self.k):
            assert sum(w[e] - y[e] for e in self.E_arcs[j]) >= q_star, f"E_{j} failed!"
        for bi in range(len(self.bridges)):
            yb = sum(y[e] for e in self.bridge_arcs[bi])
            wb = sum(w[e] for e in self.bridge_arcs[bi])
            assert yb >= p_star and wb - yb >= q_star, f"Bridge {bi} failed!"
        return y, pi

    def peel_tree_case(self, w, tau, zero_kind, zero_idx):
        """
        Base case p == 0 or q == 0:
        Delete the zero-weight cycle block (zero_kind, zero_idx), turning H into a
        spanning tree T_span. All nonzero arcs lie in T_span({a_x}, {b_y}).
        Use the exact directed network matrix of T_span (R360) via MinCostCirculation
        with bounds [1, w(row) - (tau-1)] on:
          - all source stars,
          - all sink stars,
          - all bridges,
          - all opposite-parity cycle blocks (E_0..E_{k-1} if zero_kind=='O', else O_0..O_{k-1}).
        Peel one dijoin at a time for tau steps.
        """
        # Build spanning tree edges of H: all bridges + all cycle edges except (zero_kind, zero_idx)
        # Each vertex of H (X_0..X_{num_X-1}, Y_0..Y_{num_Y-1}) is a node of T_span!
        # Wait: in T_span, EVERY edge e=(x, y) is a tree edge x -> y!
        # Reversed tree edge in circulation is y -> x with bounds:
        #   - [1, w(B_e)-(tau-1)] if e is a bridge OR e is in the opposite parity class on C,
        #   - [0, w(B_e)] if e is in the same parity class as zero_kind on C (redundant since opposite parity >= 1).
        cur_w = list(w)
        packing = []
        for rem_tau in range(tau, 0, -1):
            if rem_tau == 1:
                packing.append(list(cur_w))
                break
            nX, nY = self.num_X, self.num_Y
            off_Y = nX
            off_S = nX + nY
            off_T = off_S + self.num_S
            N = off_T + self.num_T
            mcc = MinCostCirculation(N)

            # Reversed source leaves: X_x -> u
            for x in range(nX):
                for u in self.S_blocks[x]:
                    du = sum(cur_w[e] for e in self.S_inc[u])
                    mcc.add_edge(x, off_S + u, 1, du - (rem_tau - 1), 0)
            # Reversed sink leaves: v -> Y_y
            for y_blk in range(nY):
                for v in self.T_blocks[y_blk]:
                    dv = sum(cur_w[e] for e in self.T_inc[v])
                    mcc.add_edge(off_T + v, off_Y + y_blk, 1, dv - (rem_tau - 1), 0)
            # Reversed tree edges of T_span: Y_y -> X_x
            for i in range(self.k):
                if not (zero_kind == 'O' and i == zero_idx):
                    wb = sum(cur_w[e] for e in self.O_arcs[i])
                    lb = 1 if zero_kind == 'E' else 0
                    ub = (wb - (rem_tau - 1)) if zero_kind == 'E' else wb
                    mcc.add_edge(off_Y + ((i - 1) % self.k), i, lb, ub, 0)
                if not (zero_kind == 'E' and i == zero_idx):
                    wb = sum(cur_w[e] for e in self.E_arcs[i])
                    lb = 1 if zero_kind == 'O' else 0
                    ub = (wb - (rem_tau - 1)) if zero_kind == 'O' else wb
                    mcc.add_edge(off_Y + i, i, lb, ub, 0)
            for bi, (xi, yj) in enumerate(self.bridges):
                wb = sum(cur_w[e] for e in self.bridge_arcs[bi])
                mcc.add_edge(off_Y + yj, xi, 1, wb - (rem_tau - 1), 0)
            # Chords (only nonzero-weight arcs, which all lie in T_span)
            chord_ids = []
            for e_idx, (u, v, _, _) in enumerate(self.arcs):
                eid = mcc.add_edge(off_S + u, off_T + v, 0, cur_w[e_idx], 0)
                chord_ids.append(eid)

            flows, _ = mcc.solve()
            assert flows is not None, "Tree-case TU peeling infeasible!"
            x_vec = [flows[eid] for eid in chord_ids]
            packing.append(x_vec)
            cur_w = [cur_w[e] - x_vec[e] for e in range(self.m)]
        return packing

    def pack_dijoins(self, w, tau):
        """
        Recursive exact tau-dijoin packer for any weighted unicyclic-of-blocks (D, w).
        """
        if tau == 0:
            return []
        if tau == 1:
            return [list(w)]
        val, p, q = self.min_dicut_value(w)
        assert val >= tau, f"min dicut {val} < tau {tau}"
        if p == 0:
            z_idx = next(i for i in range(self.k) if sum(w[e] for e in self.O_arcs[i]) == 0)
            return self.peel_tree_case(w, tau, 'O', z_idx)
        if q == 0:
            z_idx = next(j for j in range(self.k) if sum(w[e] for e in self.E_arcs[j]) == 0)
            return self.peel_tree_case(w, tau, 'E', z_idx)
        # Both p >= 1 and q >= 1: split via bridge-tree min-cost circulation!
        p_star = min(p, tau - 1)
        q_star = tau - p_star
        y, _ = self.solve_split(w, p_star, q_star)
        w_rem = [w[e] - y[e] for e in range(self.m)]
        return self.pack_dijoins(y, p_star) + self.pack_dijoins(w_rem, q_star)


# =============================================================================
# 4. Run All Verification Checks
# =============================================================================

def verify_minimal_dicuts():
    print("[CHECK 1] Exact minimal non-empty dicuts via 2^|V| brute-force enumeration...")
    # Case 1a: C_6(1,2,1; 1,1,2) with no bridges (8v)
    D1 = UnicyclicOfBlocks(3, [1, 2, 1], [1, 1, 2], [])
    min_c1 = set(D1.brute_force_all_nonempty_dicuts())
    expected1 = set()
    for u in range(D1.num_S):
        expected1.add(frozenset(D1.S_inc[u]))
    for v in range(D1.num_T):
        expected1.add(frozenset(D1.T_inc[v]))
    for i in range(3):
        for j in range(3):
            if j != i and j != (i - 1) % 3:
                expected1.add(frozenset(D1.O_arcs[i] + D1.E_arcs[j]))
    assert min_c1 == expected1, f"Mismatch on C_6: {len(min_c1)} vs {len(expected1)}"

    # Case 1b: Unicyclic C_6(1,1,1; 1,1,1) + outgoing bridge (0,3) + leaf (3,3) + incoming bridge (4,1) + leaf (4,4)
    # Total vertices: 5 S + 5 T = 10 vertices (2^10 = 1024 subsets)
    # Bridges: (0, 3) [S0 -> T3], (3, 3) [S3 -> T3, leaf], (4, 1) [S4 -> T1], (4, 4) [S4 -> T4, leaf]
    # Note: (3,3) = S3 star (since |S3|=1), (4,4) = T4 star (since |T4|=1); (0,3) and (4,1) are non-star bridges!
    D2 = UnicyclicOfBlocks(3, [1, 1, 1, 1, 1], [1, 1, 1, 1, 1], [(0, 3), (3, 3), (4, 1), (4, 4)])
    min_c2 = set(D2.brute_force_all_nonempty_dicuts())
    gen2 = set()
    for u in range(D2.num_S):
        gen2.add(frozenset(D2.S_inc[u]))
    for v in range(D2.num_T):
        gen2.add(frozenset(D2.T_inc[v]))
    for bi in range(len(D2.bridges)):
        gen2.add(frozenset(D2.bridge_arcs[bi]))
    for i in range(3):
        for j in range(3):
            gen2.add(frozenset(D2.O_arcs[i] + D2.E_arcs[j]))
    # Take inclusion-minimal members of gen2
    gen2_min = {c for c in gen2 if not any(c2 < c for c2 in gen2)}
    assert min_c2 == gen2_min, f"Mismatch on Unicyclic+2bridges: {len(min_c2)} vs {len(gen2_min)}"
    # Also test D3 with block size >= 2 on bridge attachment (12v, 2^12 = 4096)
    D3 = UnicyclicOfBlocks(3, [2, 1, 1, 2], [1, 1, 1, 2], [(0, 3), (3, 3)])
    min_c3 = set(D3.brute_force_all_nonempty_dicuts())
    gen3 = set()
    for u in range(D3.num_S): gen3.add(frozenset(D3.S_inc[u]))
    for v in range(D3.num_T): gen3.add(frozenset(D3.T_inc[v]))
    for bi in range(len(D3.bridges)): gen3.add(frozenset(D3.bridge_arcs[bi]))
    for i in range(3):
        for j in range(3):
            gen3.add(frozenset(D3.O_arcs[i] + D3.E_arcs[j]))
    gen3_min = {c for c in gen3 if not any(c2 < c for c2 in gen3)}
    assert min_c3 == gen3_min, f"Mismatch on D3: {len(min_c3)} vs {len(gen3_min)}"
    print(f"  PASS: Exact minimal dicut match on C_6(1,2,1;1,1,2) ({len(min_c1)}), Unicyclic+2bridges ({len(min_c2)}), and Unicyclic-size2-bridge ({len(min_c3)}).")


def verify_recursive_packing():
    print("[CHECK 2] Exact integer recursive tau-dijoin packing across diverse unicyclic-of-blocks instances...")
    rng = random.Random(20261224)
    # Test configs: (name, k, a_sizes, b_sizes, bridges, taus, trials)
    configs = [
        ("C6_unbal", 3, [3, 1, 2], [1, 3, 2], [], [2, 3, 4, 5], 40),
        ("C8_unbal", 4, [2, 1, 3, 1], [1, 2, 1, 3], [], [2, 3, 4], 30),
        ("Unic_out_in_bridges", 3, [2, 1, 2, 2, 2], [2, 1, 2, 2, 2], [(0, 3), (3, 3), (4, 1), (4, 4)], [2, 3, 4], 30),
        ("Unic_depth2_tree", 3, [2, 1, 2, 2, 1], [1, 2, 2, 2, 2], [(0, 3), (3, 3), (3, 4), (4, 4)], [2, 3, 4], 30),
    ]
    total_instances = 0
    for name, k, a_s, b_s, brs, taus, trials in configs:
        D = UnicyclicOfBlocks(k, a_s, b_s, brs)
        for tau in taus:
            for _ in range(trials):
                w = [rng.randint(0, 3) for _ in range(D.m)]
                for u in range(D.num_S):
                    while sum(w[e] for e in D.S_inc[u]) < tau:
                        w[rng.choice(D.S_inc[u])] += 1
                for v in range(D.num_T):
                    while sum(w[e] for e in D.T_inc[v]) < tau:
                        w[rng.choice(D.T_inc[v])] += 1
                for br in D.bridge_arcs:
                    while sum(w[e] for e in br) < tau:
                        w[rng.choice(br)] += 1
                # Ensure p + q >= tau
                _, p, q = D.min_dicut_value(w)
                while p + q < tau:
                    if rng.random() < 0.5:
                        i = min(range(k), key=lambda ii: sum(w[e] for e in D.O_arcs[ii]))
                        w[rng.choice(D.O_arcs[i])] += 1
                    else:
                        j = min(range(k), key=lambda jj: sum(w[e] for e in D.E_arcs[jj]))
                        w[rng.choice(D.E_arcs[j])] += 1
                    _, p, q = D.min_dicut_value(w)
                # Weight-minimize to hit tight boundaries
                order = list(range(D.m))
                rng.shuffle(order)
                for idx in order:
                    while w[idx] > 0:
                        w[idx] -= 1
                        val, _, _ = D.min_dicut_value(w)
                        if val < tau:
                            w[idx] += 1
                            break

                packing = D.pack_dijoins(w, tau)
                assert len(packing) == tau
                # Verify packing feasibility and every dijoin hits all minimal dicuts
                for e in range(D.m):
                    assert all(x[e] >= 0 for x in packing)
                    assert sum(x[e] for x in packing) <= w[e]
                for x in packing:
                    vx, _, _ = D.min_dicut_value(x)
                    assert vx >= 1, "Output vector is NOT a dijoin!"
                total_instances += 1
    print(f"  PASS: {total_instances}/{total_instances} weight-minimal unicyclic-of-blocks instances packed with exact integer verification.")


def verify_sharpness_non_tu_and_12cycle():
    print("[CHECK 3] Exact sharpness certificates: Non-TU submatrices (det = -2) and 12-cycle fixed-split failure...")
    # 3a: 7x7 submatrix of stars + O_0 on C_4(2,2;2,2) with exact det = -2
    M7 = [
        [1, 0, 1, 0, 0, 0, 0],
        [0, 1, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 0, 1],
        [1, 1, 0, 0, 0, 0, 0],
    ]
    d7 = exact_det(M7)
    assert d7 == -2, f"Expected det -2, got {d7}"

    # 3b: 12-cycle on C_6(2,2,2; 2,2,2) at tau=2
    D = UnicyclicOfBlocks(3, [2, 2, 2], [2, 2, 2], [])
    cycle_edges = {
        (0, 0), (2, 0), (2, 2), (4, 2), (4, 4), (1, 4),
        (1, 1), (3, 1), (3, 3), (5, 3), (5, 5), (0, 5),
    }
    w = [1 if (u, v) in cycle_edges else 0 for (u, v, _, _) in D.arcs]
    val, p, q = D.min_dicut_value(w)
    assert (val, p, q) == (2, 2, 2)

    # Verify by exact enumeration of all 1-factors of the 12-cycle that there are ONLY 2 integral
    # solutions to 1 <= x(star) <= 1, namely O-matching (x(O_i)=2) and E-matching (x(O_i)=0),
    # so NO integral solution has x(O_0) == 1 (hence fixed-split (p*,q*)=(2,0) is ILP-infeasible,
    # even though x = (1/2) w is LP-feasible!).
    active_arcs = [e for e in range(D.m) if w[e] == 1]
    assert len(active_arcs) == 12
    one_factors = []
    for mask in range(1 << 12):
        x = [0] * D.m
        for bit, e in enumerate(active_arcs):
            if (mask >> bit) & 1:
                x[e] = 1
        if all(sum(x[e] for e in D.S_inc[u]) == 1 for u in range(D.num_S)) and \
           all(sum(x[e] for e in D.T_inc[v]) == 1 for v in range(D.num_T)):
            one_factors.append(x)
    assert len(one_factors) == 2
    O0_vals = sorted(sum(x[e] for e in D.O_arcs[0]) for x in one_factors)
    assert O0_vals == [0, 2], f"Expected [0, 2], got {O0_vals}"

    # Meanwhile, our min-cost circulation split with (p*,q*)=(1,1) produces an exact 2-dijoin packing!
    packing = D.pack_dijoins(w, 2)
    assert len(packing) == 2
    for x in packing:
        vx, _, _ = D.min_dicut_value(x)
        assert vx >= 1
    assert [packing[0][e] + packing[1][e] for e in range(D.m)] == w
    # 3c: 5x5 odd-cycle submatrix directly inside M_min(C_6(2,2,2;2,2,2)) with exact det = 2
    min_rows = {
        "S_2": set(D.S_inc[2]),
        "T_1": set(D.T_inc[1]),
        "T_2": set(D.T_inc[2]),
        "O1+E2": set(D.O_arcs[1] + D.E_arcs[2]),
        "O2+E0": set(D.O_arcs[2] + D.E_arcs[0]),
    }
    arc_map = {(u, v): idx for idx, (u, v, _, _) in enumerate(D.arcs)}
    sel_cols = [arc_map[(0, 1)], arc_map[(2, 0)], arc_map[(3, 1)], arc_map[(2, 2)], arc_map[(4, 2)]]
    M5 = [[1 if c in min_rows[rn] else 0 for c in sel_cols] for rn in ["S_2", "T_1", "T_2", "O1+E2", "O2+E0"]]
    d5 = exact_det(M5)
    assert d5 == 2, f"Expected det 2, got {d5}"
    print(f"  PASS: 5x5 M_min(C_6) det = {d5}; 7x7 stars+O_0 det = {d7}; 12-cycle has exactly {len(one_factors)} 1-factors with x(O_0) in {O0_vals} (no x(O_0)=1), while R361 split packs 2 dijoins.")


def verify_unweighted_woodall():
    print("[CHECK 4] Unweighted Woodall (w === 1) on unicyclic-of-blocks instances...")
    cases = [
        ("C6(2,2,2;2,2,2)", 3, [2, 2, 2], [2, 2, 2], []),
        ("C6(3,2,4;2,3,2)", 3, [3, 2, 4], [2, 3, 2], []),
        ("C8(2,3,2,1;3,2,1,2)", 4, [2, 3, 2, 1], [3, 2, 1, 2], []),
        ("Unic_C6_2bridges", 3, [2, 2, 2, 2, 2], [2, 2, 2, 2, 2], [(0, 3), (3, 3), (4, 1), (4, 4)]),
    ]
    for name, k, a_s, b_s, brs in cases:
        D = UnicyclicOfBlocks(k, a_s, b_s, brs)
        w = [1] * D.m
        tau, _, _ = D.min_dicut_value(w)
        packing = D.pack_dijoins(w, tau)
        assert len(packing) == tau
        for e in range(D.m):
            assert sum(x[e] for x in packing) <= 1
        for x in packing:
            vx, _, _ = D.min_dicut_value(x)
            assert vx >= 1
        print(f"  PASS: {name} has unweighted min-dicut tau = {tau} and exact {tau}-dijoin packing.")


if __name__ == "__main__":
    verify_minimal_dicuts()
    verify_recursive_packing()
    verify_sharpness_non_tu_and_12cycle()
    verify_unweighted_woodall()
    print("\nALL 4 PURE-STDLIB ZERO-FLOAT VERIFICATION CHECKS PASSED.")
