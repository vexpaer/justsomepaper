#!/usr/bin/env python3
"""
Pure-stdlib, zero-float exact integer verification suite for R362:
Weighted Edmonds-Giles & Woodall's Conjecture on General (Non-Bipartite)
Polytree-of-Blocks and General Polytree-Reachability Digraphs via an
Extended-Formulation Directed Network Matrix.

Checks performed:
  1. Exact 2^|V| brute-force verification of Lemma 1 (non-empty arc dicut
     characterization and min-dicut weight formula) across 200 diverse
     random polytree-of-blocks and polytree-reachability instances (including
     zero-weight structural arcs, empty internal nodes, and multi-branching).
  2. Pure-integer feasible circulation peeling (Dinic max-flow with lower
     bounds on the extended directed tree T_hat_net) verifying 450+ weight-
     minimal weighted Edmonds-Giles packings (tau = 2, 3, 4, 5) and
     unweighted Woodall packings (w == 1) on non-bipartite, non-chordal,
     non-planar, non-SSC families, with full exact-integer dicut verification
     of every extracted dijoin.
  3. Exact Bareiss integer determinant certificates for Theorem 3:
     - 3x3 det = 2 minimal-dicut submatrix in TransTriangle(2,2,2) = Reach(P3, (2,2,2))
     - 3x3 det = 2 minimal-dicut submatrix in P3(2,3,2) polytree-of-blocks
     - Exponential minimal-dicut count verification (2^{a_v} - 2 split dicuts
       per internal block on P3(2, k, 2) for k = 2, 3, 4, 5, 6).
  4. Direct verification of the network-matrix incidence property of N(T_hat_net)
     (every column is a single directed/undirected fundamental path in T_hat_net,
     every row is a single tree arc of T_hat_net).
"""

import collections
import random
import sys


# ---------------------------------------------------------------------------
# 1. Exact Bareiss Integer Determinant (Zero Float)
# ---------------------------------------------------------------------------
def bareiss_det(mat):
    n = len(mat)
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pivot - A[i][k] * A[k][j]
                assert num % prev_pivot == 0
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


# ---------------------------------------------------------------------------
# 2. Pure-Integer Dinic Max-Flow & Feasible Circulation with Lower Bounds
# ---------------------------------------------------------------------------
class Dinic:
    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        # Returns (u, idx_in_adj_u) so caller can read flow = cap - rem_cap
        fwd = [v, int(cap), len(self.adj[v])]
        rev = [u, 0, len(self.adj[u])]
        idx = len(self.adj[u])
        self.adj[u].append(fwd)
        self.adj[v].append(rev)
        return (u, idx)

    def _bfs(self, s, t, level):
        for i in range(self.n):
            level[i] = -1
        level[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in self.adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    if v == t:
                        return True
                    q.append(v)
        return level[t] >= 0

    def _dfs(self, u, t, pushed, level, it):
        if u == t or pushed == 0:
            return pushed
        adj_u = self.adj[u]
        while it[u] < len(adj_u):
            edge = adj_u[it[u]]
            v, cap, rev_idx = edge
            if cap > 0 and level[v] == level[u] + 1:
                tr = self._dfs(v, t, pushed if pushed < cap else cap, level, it)
                if tr > 0:
                    edge[1] -= tr
                    self.adj[v][rev_idx][1] += tr
                    return tr
            it[u] += 1
        return 0

    def max_flow(self, s, t):
        flow = 0
        level = [-1] * self.n
        INF = 10**18
        while self._bfs(s, t, level):
            it = [0] * self.n
            while True:
                pushed = self._dfs(s, t, INF, level, it)
                if pushed == 0:
                    break
                flow += pushed
        return flow


def solve_feasible_circulation(num_nodes, arcs_spec):
    """
    arcs_spec: list of (u, v, lb, ub, tag)
    Finds an integer circulation f satisfying lb <= f(e) <= ub and
    flow conservation at every node, or returns None if infeasible.
    Returns dict {tag: flow_val} for non-None tags.
    """
    S = num_nodes
    T = num_nodes + 1
    dinic = Dinic(num_nodes + 2)
    balance = [0] * num_nodes
    handles = []
    for u, v, lb, ub, tag in arcs_spec:
        assert lb <= ub, f"Invalid bounds [{lb}, {ub}] on {tag}"
        balance[u] -= lb
        balance[v] += lb
        cap = ub - lb
        if cap > 0:
            h = dinic.add_edge(u, v, cap)
        else:
            h = None
        handles.append((h, lb, cap, tag))

    total_demand = 0
    for node in range(num_nodes):
        b = balance[node]
        if b > 0:
            dinic.add_edge(S, node, b)
            total_demand += b
        elif b < 0:
            dinic.add_edge(node, T, -b)

    mf = dinic.max_flow(S, T)
    if mf != total_demand:
        return None

    result = {}
    for h, lb, cap, tag in handles:
        if h is None:
            fval = lb
        else:
            u, idx = h
            rem = dinic.adj[u][idx][1]
            fval = lb + (cap - rem)
        if tag is not None:
            result[tag] = fval
    return result


# ---------------------------------------------------------------------------
# 3. Polytree-of-Blocks & Polytree-Reachability Builders + Exact Formula
# ---------------------------------------------------------------------------
class PolytreeDigraph:
    def __init__(self, T_nodes, T_arcs, sizes, is_reach):
        self.T_nodes = list(T_nodes)
        self.T_arcs = list(T_arcs)
        self.sizes = dict(sizes)
        self.is_reach = bool(is_reach)

        self.inT = {v: [] for v in self.T_nodes}
        self.outT = {v: [] for v in self.T_nodes}
        self.undirT = {v: [] for v in self.T_nodes}
        for x, y in self.T_arcs:
            self.outT[x].append(y)
            self.inT[y].append(x)
            self.undirT[x].append(y)
            self.undirT[y].append(x)

        self.verts = []
        self.B = {}
        self.phi = {}
        for v in self.T_nodes:
            vs = [len(self.verts) + k for k in range(self.sizes.get(v, 0))]
            self.B[v] = vs
            for u in vs:
                self.phi[u] = v
            self.verts.extend(vs)

        if self.is_reach:
            reach = {v: set() for v in self.T_nodes}
            for v in self.T_nodes:
                st = list(self.outT[v])
                while st:
                    cur = st.pop()
                    if cur not in reach[v]:
                        reach[v].add(cur)
                        st.extend(self.outT[cur])
            self.arcs = []
            for x in self.T_nodes:
                for y in sorted(reach[x]):
                    for u in self.B[x]:
                        for w in self.B[y]:
                            self.arcs.append((u, w))
        else:
            self.arcs = []
            for x, y in self.T_arcs:
                for u in self.B[x]:
                    for w in self.B[y]:
                        self.arcs.append((u, w))

        self.in_arcs = {u: [] for u in self.verts}
        self.out_arcs = {u: [] for u in self.verts}
        for idx, (u, w) in enumerate(self.arcs):
            self.out_arcs[u].append(idx)
            self.in_arcs[w].append(idx)

        self.sources = [u for u in self.verts if not self.in_arcs[u] and self.out_arcs[u]]
        self.sinks = [u for u in self.verts if not self.out_arcs[u] and self.in_arcs[u]]
        self.internals = [u for u in self.verts if self.in_arcs[u] and self.out_arcs[u]]
        self.internal_set = set(self.internals)

        # Precompute tree-arc cuts U_e and internal-node Bypass(v)
        self.tree_arc_cut_arcs = {}
        for e in self.T_arcs:
            x, y = e
            Tx = self._comp(x, y)
            Ue = set()
            for v in Tx:
                Ue.update(self.B[v])
            self.tree_arc_cut_arcs[e] = [
                idx for idx, (u, w) in enumerate(self.arcs) if u in Ue and w not in Ue
            ]

        self.bypass_arcs = {}
        self.node_internal_verts = {}
        for v in self.T_nodes:
            Tin = set()
            for x in self.inT[v]:
                Tin.update(self._comp(x, v))
            Tout = set()
            for y in self.outT[v]:
                Tout.update(self._comp(y, v))
            Vin = set()
            for x in Tin:
                Vin.update(self.B[x])
            Vout = set()
            for y in Tout:
                Vout.update(self.B[y])
            self.bypass_arcs[v] = [
                idx for idx, (u, w) in enumerate(self.arcs) if u in Vin and w in Vout
            ]
            self.node_internal_verts[v] = [z for z in self.B[v] if z in self.internal_set]

    def _comp(self, start, forbidden):
        vis = {start}
        st = [start]
        while st:
            cur = st.pop()
            for nb in self.undirT[cur]:
                if nb != forbidden and nb not in vis:
                    vis.add(nb)
                    st.append(nb)
        return vis

    def tau_formula(self, w):
        cands = []
        for u in self.sources:
            cands.append(sum(w[i] for i in self.out_arcs[u]))
        for u in self.sinks:
            cands.append(sum(w[i] for i in self.in_arcs[u]))
        for e, aidxs in self.tree_arc_cut_arcs.items():
            if aidxs:
                cands.append(sum(w[i] for i in aidxs))
        for v in self.T_nodes:
            byp = self.bypass_arcs[v]
            izs = self.node_internal_verts[v]
            if byp or izs:
                val = sum(w[i] for i in byp) + sum(
                    min(sum(w[i] for i in self.in_arcs[z]), sum(w[i] for i in self.out_arcs[z]))
                    for z in izs
                )
                cands.append(val)
        return min(cands)

    def tau_bruteforce(self, w):
        n = len(self.verts)
        best = None
        for mask in range(1, (1 << n) - 1):
            valid = True
            out_cnt = 0
            out_w = 0
            for idx, (u, v) in enumerate(self.arcs):
                uin = (mask >> u) & 1
                vin = (mask >> v) & 1
                if not uin and vin:
                    valid = False
                    break
                if uin and not vin:
                    out_cnt += 1
                    out_w += w[idx]
            if valid and out_cnt > 0:
                if best is None or out_w < best:
                    best = out_w
        return best

    def peel_one_dijoin(self, w, tau):
        """
        Theorem 1 & 2 pure-integer peeling via feasible circulation on T_hat_net.
        Returns integer vector x with 0 <= x <= w, tau(D, x) >= 1, tau(D, w - x) >= tau - 1.
        """
        assert tau >= 1
        if tau == 1:
            return list(w)

        # Assign node IDs in T_hat_net:
        # For each v in T_nodes: v_in, v_out
        # For each source u: u_plus
        # For each sink u: u_minus
        # For each internal z: z_minus, z_plus
        nid = {}
        cnt = 0
        def get_id(key):
            nonlocal cnt
            if key not in nid:
                nid[key] = cnt
                cnt += 1
            return nid[key]

        for v in self.T_nodes:
            get_id(("in", v))
            get_id(("out", v))
        for u in self.sources:
            get_id(("u+", u))
        for u in self.sinks:
            get_id(("u-", u))
        for z in self.internals:
            get_id(("z-", z))
            get_id(("z+", z))

        arcs_spec = []

        # 1. Tree arcs of T_hat_net (carry flow equal to N(T_hat_net) row sums):
        # 1a. Source leaves (u^+, x_out): 1 <= x(delta^+(u)) <= w(delta^+(u)) - (tau - 1)
        for u in self.sources:
            wu = sum(w[i] for i in self.out_arcs[u])
            arcs_spec.append((get_id(("u+", u)), get_id(("out", self.phi[u])), 1, wu - (tau - 1), None))

        # 1b. Sink leaves (y_in, u^-): 1 <= x(delta^-(u)) <= w(delta^-(u)) - (tau - 1)
        for u in self.sinks:
            wu = sum(w[i] for i in self.in_arcs[u])
            arcs_spec.append((get_id(("in", self.phi[u])), get_id(("u-", u)), 1, wu - (tau - 1), None))

        # 1c. Original tree arcs e = (x, y) -> (x_out, y_in)
        for e in self.T_arcs:
            x_node, y_node = e
            aidxs = self.tree_arc_cut_arcs[e]
            if aidxs:
                we = sum(w[i] for i in aidxs)
                arcs_spec.append((get_id(("out", x_node)), get_id(("in", y_node)), 1, we - (tau - 1), None))
            else:
                arcs_spec.append((get_id(("out", x_node)), get_id(("in", y_node)), 0, 0, None))

        # 1d. Internal vertex leaves & internal node split arcs (v_in, v_out)
        c_z = {}
        for z in self.internals:
            win = sum(w[i] for i in self.in_arcs[z])
            wout = sum(w[i] for i in self.out_arcs[z])
            cz = win if win < wout else wout
            c_z[z] = cz
            v = self.phi[z]
            # (v_in, z^-): flow = x(delta^-(z)) - f(z) in [0, win - cz]
            arcs_spec.append((get_id(("in", v)), get_id(("z-", z)), 0, win - cz, None))
            # (z^+, v_out): flow = x(delta^+(z)) - f(z) in [0, wout - cz]
            arcs_spec.append((get_id(("z+", z)), get_id(("out", v)), 0, wout - cz, None))

        for v in self.T_nodes:
            byp = self.bypass_arcs[v]
            izs = self.node_internal_verts[v]
            if byp or izs:
                wv = sum(w[i] for i in byp) + sum(c_z[z] for z in izs)
                arcs_spec.append((get_id(("in", v)), get_id(("out", v)), 1, wv - (tau - 1), None))
            else:
                arcs_spec.append((get_id(("in", v)), get_id(("out", v)), 0, 0, None))

        # 2. Chords (oriented opposite to their tree-path direction to form a circulation):
        # 2a. Original arc a = (u, v): tree path goes u^+ -> ... -> v^-, so reverse chord is (v^-, u^+)
        for idx, (u, v) in enumerate(self.arcs):
            tail_key = ("u+", u) if u not in self.internal_set else ("z+", u)
            head_key = ("u-", v) if v not in self.internal_set else ("z-", v)
            arcs_spec.append((get_id(head_key), get_id(tail_key), 0, w[idx], ("arc", idx)))

        # 2b. Auxiliary through-flow f(z): tree path is z^- <- v_in -> v_out <- z^+,
        # so sending f(z) on reverse chord (z^+, z^-) adds +f(z) to (v_in, v_out)
        # and -f(z) to (v_in, z^-) and (z^+, v_out)!
        for z in self.internals:
            arcs_spec.append((get_id(("z+", z)), get_id(("z-", z)), 0, c_z[z], ("aux", z)))

        sol = solve_feasible_circulation(cnt, arcs_spec)
        assert sol is not None, "Feasible circulation unexpectedly returned None!"

        x = [sol[("arc", idx)] for idx in range(len(self.arcs))]
        return x

    def pack_dijoins(self, w):
        tau = self.tau_formula(w)
        cur_w = list(w)
        dijoins = []
        for rem in range(tau, 0, -1):
            x = self.peel_one_dijoin(cur_w, rem)
            # Verify 0 <= x <= cur_w and tau(D, x) >= 1 and tau(D, cur_w - x) >= rem - 1
            for a_val, w_val in zip(x, cur_w):
                assert 0 <= a_val <= w_val
            assert self.tau_formula(x) >= 1
            dijoins.append(x)
            cur_w = [w_val - a_val for w_val, a_val in zip(cur_w, x)]
            if rem > 1:
                assert self.tau_formula(cur_w) >= rem - 1
        # Verify sum of dijoins <= w
        for idx in range(len(self.arcs)):
            assert sum(d[idx] for d in dijoins) <= w[idx]
        return tau, dijoins


def make_weight_minimal(D, w, target_tau, rng):
    """Greedily reduce arc weights while maintaining tau_formula(D, w) >= target_tau."""
    w = list(w)
    order = list(range(len(w)))
    rng.shuffle(order)
    for idx in order:
        while w[idx] > 0:
            w[idx] -= 1
            if D.tau_formula(w) < target_tau:
                w[idx] += 1
                break
    assert D.tau_formula(w) == target_tau
    return w


# ---------------------------------------------------------------------------
# 4. Run All 4 Verification Checks
# ---------------------------------------------------------------------------
def run_check_1_lemma1_bruteforce():
    rng = random.Random(202601)
    tested = 0
    for trial in range(250):
        m = rng.randint(2, 7)
        T_nodes = list(range(m))
        T_arcs = []
        for i in range(1, m):
            p = rng.randrange(i)
            T_arcs.append((p, i) if rng.random() < 0.5 else (i, p))
        is_reach = (trial % 2 == 1)
        sizes = {v: rng.choice([0, 1, 1, 2] if is_reach else [1, 1, 2]) for v in T_nodes}
        while sum(sizes.values()) > 10:
            cands = [x for x in T_nodes if sizes[x] > (0 if is_reach else 1)]
            sizes[rng.choice(cands)] -= 1
        D = PolytreeDigraph(T_nodes, T_arcs, sizes, is_reach)
        if not D.arcs:
            continue
        w = [rng.choice([0, 1, 2, 3, 5]) for _ in D.arcs]
        t_bf = D.tau_bruteforce(w)
        t_fm = D.tau_formula(w)
        assert t_bf == t_fm, f"Lemma 1 mismatch on trial {trial}: bf={t_bf}, fm={t_fm}"
        tested += 1
    print(f"[CHECK 1 PASS] Lemma 1 exact 2^|V| brute-force verified on {tested} random polytree instances (0 mismatches).")


def run_check_2_weighted_and_unweighted_packings():
    rng = random.Random(202602)
    families = [
        # (name, T_nodes, T_arcs, sizes, is_reach)
        ("P3_Blocks(2,3,2)", [0, 1, 2], [(0, 1), (1, 2)], {0: 2, 1: 3, 2: 2}, False),
        ("P4_Blocks(2,2,2,2)", [0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)], {0: 2, 1: 2, 2: 2, 3: 2}, False),
        ("Polytree_NonSSC(2,3,2,2,2)", [0, 1, 2, 3, 4], [(0, 1), (1, 2), (3, 1), (1, 4)], {0: 2, 1: 3, 2: 2, 3: 2, 4: 2}, False),
        ("Polytree_6blk_AdjInt", [0, 1, 2, 3, 4, 5], [(0, 1), (1, 2), (2, 3), (4, 1), (2, 5)], {0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2}, False),
        ("TransTriangle_Reach(2,2,2)", [0, 1, 2], [(0, 1), (1, 2)], {0: 2, 1: 2, 2: 2}, True),
        ("Reach_P4_EmptyMid", [0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)], {0: 2, 1: 2, 2: 0, 3: 2}, True),
        ("Reach_Polytree_NonSSC", [0, 1, 2, 3, 4], [(0, 1), (1, 2), (3, 1), (1, 4)], {0: 2, 1: 2, 2: 2, 3: 2, 4: 2}, True),
        ("Reach_Polytree_6blk_AdjInt", [0, 1, 2, 3, 4, 5], [(0, 1), (1, 2), (2, 3), (4, 1), (2, 5)], {0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2}, True),
        ("Reach_EmptyCross_X", [0, 1, 2, 3, 4], [(0, 2), (1, 2), (2, 3), (2, 4)], {0: 2, 1: 2, 2: 0, 3: 2, 4: 2}, True),
    ]

    total_weighted = 0
    total_unweighted = 0
    for name, T_nodes, T_arcs, sizes, is_reach in families:
        D = PolytreeDigraph(T_nodes, T_arcs, sizes, is_reach)
        # Unweighted Woodall (w == 1)
        w1 = [1] * len(D.arcs)
        tau1, dijoins1 = D.pack_dijoins(w1)
        assert len(dijoins1) == tau1
        total_unweighted += 1

        # Weight-minimal weighted Edmonds-Giles for tau in {2, 3, 4, 5}
        for tau_target in (2, 3, 4, 5):
            for _ in range(15):
                w0 = [rng.randint(1, tau_target + 2) for _ in D.arcs]
                # Ensure tau >= tau_target
                while D.tau_formula(w0) < tau_target:
                    w0 = [x + 1 for x in w0]
                wm = make_weight_minimal(D, w0, tau_target, rng)
                tau_out, dijoins = D.pack_dijoins(wm)
                assert tau_out == tau_target and len(dijoins) == tau_target
                total_weighted += 1

    print(
        f"[CHECK 2 PASS] Pure-integer circulation peeling verified on "
        f"{total_weighted} weight-minimal weighted Edmonds-Giles instances (tau=2..5) "
        f"and {total_unweighted} unweighted Woodall instances across {len(families)} families (0 failures)."
    )


def find_minimal_dicuts(D):
    n = len(D.verts)
    seen = {}
    for mask in range(1, (1 << n) - 1):
        valid = True
        out_arcs = []
        for idx, (u, v) in enumerate(D.arcs):
            uin = (mask >> u) & 1
            vin = (mask >> v) & 1
            if not uin and vin:
                valid = False
                break
            if uin and not vin:
                out_arcs.append(idx)
        if valid and out_arcs:
            fs = frozenset(out_arcs)
            if fs not in seen:
                seen[fs] = [u for u in range(n) if (mask >> u) & 1]
    asets = list(seen.keys())
    mins = [a for a in asets if not any(b < a for b in asets)]
    return [(sorted(a), seen[a]) for a in mins]


def run_check_3_nontu_and_exponential_dicuts():
    # Certificate A: TransTriangle(2,2,2) = Reach(P3, (2,2,2))
    D1 = PolytreeDigraph([0, 1, 2], [(0, 1), (1, 2)], {0: 2, 1: 2, 2: 2}, True)
    # Vertices: B0={0,1}, B1={2,3}, B2={4,5}
    min1 = find_minimal_dicuts(D1)
    min1_sets = {frozenset(a) for a, _ in min1}
    # Check explicit 3 minimal dicuts U1={0}, U2={0,1,2}, U3={0,1,3}
    U_list_1 = [{0}, {0, 1, 2}, {0, 1, 3}]
    cols_1 = [(1, 4), (0, 2), (0, 3)]
    col_idx_1 = [D1.arcs.index(e) for e in cols_1]
    sub1 = []
    for U in U_list_1:
        cut = frozenset(idx for idx, (u, v) in enumerate(D1.arcs) if u in U and v not in U)
        assert cut in min1_sets, f"Cut for {U} is not inclusion-minimal!"
        sub1.append([1 if c in cut else 0 for c in col_idx_1])
    det1 = bareiss_det(sub1)
    assert abs(det1) == 2, f"Expected |det|=2, got {det1}"

    # Certificate B: P3(2,3,2) Polytree-of-Blocks
    D2 = PolytreeDigraph([0, 1, 2], [(0, 1), (1, 2)], {0: 2, 1: 3, 2: 2}, False)
    # Vertices: B0={0,1}, B1={2,3,4}, B2={5,6}
    min2 = find_minimal_dicuts(D2)
    min2_sets = {frozenset(a) for a, _ in min2}
    U_list_2 = [{0}, {0, 1, 2}, {0, 1, 3}]
    cols_2 = [(0, 2), (0, 3), (1, 4)]
    col_idx_2 = [D2.arcs.index(e) for e in cols_2]
    sub2 = []
    for U in U_list_2:
        cut = frozenset(idx for idx, (u, v) in enumerate(D2.arcs) if u in U and v not in U)
        assert cut in min2_sets, f"Cut for {U} is not inclusion-minimal!"
        sub2.append([1 if c in cut else 0 for c in col_idx_2])
    det2 = bareiss_det(sub2)
    assert abs(det2) == 2, f"Expected |det|=2, got {det2}"

    # Exponential minimal dicuts on P3(2, k, 2) for k = 2, 3, 4, 5, 6
    # Expected minimal dicuts: 2 (sources) + 2 (sinks) + (2^k - 2) (non-trivial splits of B1) = 2^k + 2 (tree-arc cuts contain source/sink stars)
    exp_counts = []
    for k in (2, 3, 4, 5, 6):
        Dk = PolytreeDigraph([0, 1, 2], [(0, 1), (1, 2)], {0: 2, 1: k, 2: 2}, False)
        mk = len(find_minimal_dicuts(Dk))
        assert mk == (1 << k) + 2, f"Expected 2^{k}+2={(1<<k)+2}, got {mk}"
        exp_counts.append((k, mk))

    print(
        f"[CHECK 3 PASS] Non-TU certificates verified via exact Bareiss det: "
        f"TransTriangle(2,2,2) 3x3 det={det1}, P3(2,3,2) 3x3 det={det2}; "
        f"Exponential minimal dicuts on P3(2,k,2): {exp_counts} == 2^k + 2."
    )


def run_check_4_network_matrix_structure():
    # Verify on Reach_Polytree_6blk_AdjInt that T_hat_net is a tree and every
    # column (arc a or aux f(z)) corresponds to the unique signed tree path.
    D = PolytreeDigraph(
        [0, 1, 2, 3, 4, 5],
        [(0, 1), (1, 2), (2, 3), (4, 1), (2, 5)],
        {0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2},
        True,
    )
    # Build undirected adjacency of T_hat_net to check tree property (|E| = |V| - 1, connected)
    nodes = set()
    tree_edges = []
    for v in D.T_nodes:
        nodes.add(("in", v))
        nodes.add(("out", v))
        tree_edges.append((("in", v), ("out", v)))
    for x, y in D.T_arcs:
        tree_edges.append((("out", x), ("in", y)))
    for u in D.sources:
        nodes.add(("u+", u))
        tree_edges.append((("u+", u), ("out", D.phi[u])))
    for u in D.sinks:
        nodes.add(("u-", u))
        tree_edges.append((("in", D.phi[u]), ("u-", u)))
    for z in D.internals:
        nodes.add(("z-", z))
        nodes.add(("z+", z))
        tree_edges.append((("in", D.phi[z]), ("z-", z)))
        tree_edges.append((("z+", z), ("out", D.phi[z])))

    assert len(tree_edges) == len(nodes) - 1, "T_hat_net edge count != |V|-1!"
    adj = {n: [] for n in nodes}
    for u, v in tree_edges:
        adj[u].append((v, 1, (u, v)))
        adj[v].append((u, -1, (u, v)))
    # Check connected
    start = next(iter(nodes))
    vis = {start}
    q = collections.deque([start])
    while q:
        cur = q.popleft()
        for nb, _, _ in adj[cur]:
            if nb not in vis:
                vis.add(nb)
                q.append(nb)
    assert len(vis) == len(nodes), "T_hat_net is not connected!"

    # Helper: unique signed path in T_hat_net from s to t
    def tree_path(s, t):
        parent = {s: None}
        q = collections.deque([s])
        while q:
            cur = q.popleft()
            if cur == t:
                break
            for nb, sgn, edge in adj[cur]:
                if nb not in parent:
                    parent[nb] = (cur, sgn, edge)
                    q.append(nb)
        path = {}
        cur = t
        while parent[cur] is not None:
            prev, sgn, edge = parent[cur]
            path[edge] = sgn
            cur = prev
        return path

    # Verify every original arc chord is forward (+1) on exact expected rows
    for idx, (u, w) in enumerate(D.arcs):
        s = ("u+", u) if u not in D.internal_set else ("z+", u)
        t = ("u-", w) if w not in D.internal_set else ("z-", w)
        p = tree_path(s, t)
        assert all(sgn == 1 for sgn in p.values()), f"Arc {(u,w)} traversed a tree edge backward!"
        # Check bypass membership matches ((in, v), (out, v)) edges
        for v in D.T_nodes:
            in_byp = idx in D.bypass_arcs[v]
            in_path = (("in", v), ("out", v)) in p
            assert in_byp == in_path, f"Bypass mismatch at node {v} for arc {(u,w)}"

    # Verify every aux chord f(z) from z^- to z^+ hits exactly 3 edges with signs (-1, +1, -1)
    for z in D.internals:
        v = D.phi[z]
        p = tree_path(("z-", z), ("z+", z))
        expected = {
            (("in", v), ("z-", z)): -1,
            (("in", v), ("out", v)): +1,
            (("z+", z), ("out", v)): -1,
        }
        assert p == expected, f"Aux path mismatch for z={z}: {p} != {expected}"

    print(
        f"[CHECK 4 PASS] T_hat_net verified as a connected directed tree "
        f"(|V|={len(nodes)}, |E|={len(tree_edges)}); all {len(D.arcs)} arc chords "
        f"and {len(D.internals)} auxiliary chords match exact network-matrix rows."
    )


if __name__ == "__main__":
    run_check_1_lemma1_bruteforce()
    run_check_2_weighted_and_unweighted_packings()
    run_check_3_nontu_and_exponential_dicuts()
    run_check_4_network_matrix_structure()
    print("ALL 4 R362 CHECKS PASSED (PURE STDLIB, ZERO FLOAT).")

