#!/usr/bin/env python3
"""
Standalone pure-Python verifier for R403:
Balanced-bisection integral weighted dijoin packing below the 4d smaller-shore barrier
and exact reduction to tau = 2 at 3.5d / 3d + 1.

Standard library only. Deterministic seed = 20261226.
"""

from collections import deque
from fractions import Fraction
import heapq
import random
import time


# ---------------------------------------------------------------------------
# 1. Exact Max-Flow (Dinic) and Min-Cost Max-Flow (Successive Shortest Paths)
# ---------------------------------------------------------------------------

class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        self.g[u].append([v, cap, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])
        return (u, len(self.g[u]) - 1)

    def max_flow(self, s, t):
        flow = 0
        INF = 10**18
        while True:
            level = [-1] * self.n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, cap, _ in self.g[u]:
                    if cap > 0 and level[v] < 0:
                        level[v] = level[u] + 1
                        q.append(v)
            if level[t] < 0:
                break
            it = [0] * self.n

            def dfs(u, pushed):
                if u == t or pushed == 0:
                    return pushed
                while it[u] < len(self.g[u]):
                    e = self.g[u][it[u]]
                    v, cap, rev = e
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, min(pushed, cap))
                        if tr > 0:
                            e[1] -= tr
                            self.g[v][rev][1] += tr
                            return tr
                    it[u] += 1
                return 0

            while True:
                pushed = dfs(s, INF)
                if pushed == 0:
                    break
                flow += pushed
        return flow

    def edge_flow(self, handle):
        u, idx = handle
        v, _, rev = self.g[u][idx]
        return self.g[v][rev][1]


class MinCostFlow:
    """Exact integer min-cost max-flow with Bellman-Ford init + Johnson potentials."""
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]

    def add_edge(self, u, v, cap, cost):
        self.g[u].append([v, cap, cost, len(self.g[v])])
        self.g[v].append([u, 0, -cost, len(self.g[u]) - 1])
        return (u, len(self.g[u]) - 1)

    def solve(self, s, t, need):
        INF = 10**18
        pot = [INF] * self.n
        pot[s] = 0
        # Bellman-Ford (SPFA) for initial potentials (graph has no negative cycles)
        inq = [False] * self.n
        q = deque([s])
        inq[s] = True
        while q:
            u = q.popleft()
            inq[u] = False
            for v, cap, cost, _ in self.g[u]:
                if cap > 0 and pot[u] + cost < pot[v]:
                    pot[v] = pot[u] + cost
                    if not inq[v]:
                        inq[v] = True
                        q.append(v)

        flow = 0
        total_cost = 0
        while flow < need:
            dist = [INF] * self.n
            prev_v = [-1] * self.n
            prev_e = [-1] * self.n
            dist[s] = 0
            pq = [(0, s)]
            while pq:
                d_u, u = heapq.heappop(pq)
                if d_u != dist[u]:
                    continue
                for idx, (v, cap, cost, _) in enumerate(self.g[u]):
                    if cap > 0:
                        nd = d_u + cost + pot[u] - pot[v]
                        if nd < dist[v]:
                            dist[v] = nd
                            prev_v[v] = u
                            prev_e[v] = idx
                            heapq.heappush(pq, (nd, v))
            if dist[t] == INF:
                break
            for v in range(self.n):
                if dist[v] < INF:
                    pot[v] += dist[v]
            add = need - flow
            v = t
            while v != s:
                u = prev_v[v]
                idx = prev_e[v]
                add = min(add, self.g[u][idx][1])
                v = u
            flow += add
            total_cost += add * pot[t]
            v = t
            while v != s:
                u = prev_v[v]
                idx = prev_e[v]
                rev = self.g[u][idx][3]
                self.g[u][idx][1] -= add
                self.g[v][rev][1] += add
                v = u
        return flow, total_cost

    def edge_flow(self, handle):
        u, idx = handle
        v, _, _, rev = self.g[u][idx]
        return self.g[v][rev][1]


# ---------------------------------------------------------------------------
# 2. Cluster Block Model & Forced-Edge Bipartite Min-Cut Oracle
# ---------------------------------------------------------------------------

def cluster_totals(p, q, S_sizes, T_sizes, w):
    """Compute vertex stars, cluster totals O_i, N_j, and total weight W."""
    O_v = [[0] * S_sizes[i] for i in range(p)]
    N_v = [[0] * T_sizes[j] for j in range(q)]
    O = [0] * p
    N = [0] * q
    W = 0
    for (i, a, j, b), val in w.items():
        if val > 0:
            O_v[i][a] += val
            N_v[j][b] += val
            O[i] += val
            N[j] += val
            W += val
    return O_v, N_v, O, N, W


def forced_edge_min_cut(p, q, H, O, N, W, i0, j0):
    """
    Exact polynomial oracle for m_{i0, j0} = min { C(I, J) : i0 in I, j0 in J, I x J subset H }.
    Note C(I, J) = W - O(I) - N(J) = W - sum_{i in I} O_i - sum_{j in J} N_j.
    Maximizing O(I) + N(J) over bicliques (I, J) with i0 in I, j0 in J is equivalent to
    finding a maximum-weight independent set in the complement of H restricted to
    N_H(j0) x N_H(i0), which is a bipartite min-cut!
    Specifically:
      I subset N_H(j0) with i0 in I, J subset N_H(i0) with j0 in J,
      and (i, j) not in H forbids selecting BOTH i in I and j in J.
      Put S_cand = N_H(j0) \ {i0}, T_cand = N_H(i0) \ {j0}.
      We want to MINIMIZE O(S_cand \ I) + N(T_cand \ J) subject to:
      for every (i, j) in S_cand x T_cand with (i, j) not in H, we cannot have i in I and j in J.
      In a flow network:
        src -> i (cap O[i]) for i in S_cand
        j -> snk (cap N[j]) for j in T_cand
        i -> j (cap INF) for (i, j) in S_cand x T_cand with (i, j) not in H
      Then min-cut = min O(S_cand \ I) + N(T_cand \ J) = O(S_cand) + N(T_cand) - max(O(I \ {i0}) + N(J \ {j0}))!
      Hence min C(I, J) = W - O(N_H(j0)) - N(N_H(i0)) + min_cut!
    """
    S_nh = [i for i in range(p) if (i, j0) in H]
    T_nh = [j for j in range(q) if (i0, j) in H]
    S_cand = [i for i in S_nh if i != i0]
    T_cand = [j for j in T_nh if j != j0]
    nS = len(S_cand)
    nT = len(T_cand)
    src = 0
    snk = 1 + nS + nT
    din = Dinic(snk + 1)
    INF = 10**15
    for idx_s, i in enumerate(S_cand):
        din.add_edge(src, 1 + idx_s, O[i])
    for idx_t, j in enumerate(T_cand):
        din.add_edge(1 + nS + idx_t, snk, N[j])
    for idx_s, i in enumerate(S_cand):
        for idx_t, j in enumerate(T_cand):
            if (i, j) not in H:
                din.add_edge(1 + idx_s, 1 + nS + idx_t, INF)
    mc = din.max_flow(src, snk)
    return W - sum(O[i] for i in S_nh) - sum(N[j] for j in T_nh) + mc


def compute_tau_and_low_support(p, q, S_sizes, T_sizes, H, w, T_thresh):
    """Return (tau, I_h, J_h, oracle_calls)."""
    O_v, N_v, O, N, W = cluster_totals(p, q, S_sizes, T_sizes, w)
    tau = min(min(min(row) for row in O_v), min(min(row) for row in N_v))
    I_h = set()
    J_h = set()
    calls = 0
    for (i, j) in H:
        m_ij = forced_edge_min_cut(p, q, H, O, N, W, i, j)
        calls += 1
        if m_ij < tau:
            tau = m_ij
        if T_thresh is not None and m_ij < T_thresh:
            I_h.add(i)
            J_h.add(j)
    return tau, sorted(I_h), sorted(J_h), calls


def enumerate_maximal_bicliques(p, q, H):
    """Exact enumeration of maximal nonempty deletion bicliques (for small-instance audit)."""
    adj_S = [frozenset(j for j in range(q) if (i, j) in H) for i in range(p)]
    # Collect all nonempty intersections of subsets of adj_S via BFS
    seen_J = set()
    for i in range(p):
        if adj_S[i]:
            seen_J.add(adj_S[i])
    frontier = list(seen_J)
    while frontier:
        cur = frontier.pop()
        for i in range(p):
            inter = cur & adj_S[i]
            if inter and inter not in seen_J:
                seen_J.add(inter)
                frontier.append(inter)
    bicliques = []
    for J in seen_J:
        I = frozenset(i for i in range(p) if J.issubset(adj_S[i]))
        if I:
            bicliques.append((I, J))
    return bicliques


# ---------------------------------------------------------------------------
# 3. Balanced-Bisection Step (Arbitrary k1 / tau with y_max)
# ---------------------------------------------------------------------------

def choose_threshold(d, q, tau):
    """Exact low-cut threshold T(d, q, tau) from Theorems 1-3."""
    if tau == 2:
        return min(2 * q - 4 * d, 4 * d)
    if tau == 3:
        return 4 * d + 1
    if tau % 2 == 0:
        return 4 * d + tau - 1
    return 6 * d + tau - 2


def solve_backbone_flow(I_h, J_h, H, O, N, W, tau):
    """Find integral flow f on B meeting supplies (L, -R, N_j, -O_i) with f(e*) >= tau."""
    L = W - sum(N[j] for j in J_h)
    R = W - sum(O[i] for i in I_h)
    assert L >= tau and R >= tau, f"Backbone supplies invalid: L={L}, R={R}, tau={tau}"
    # Node indices:
    # 0: src, 1: snk, 2: ell, 3: r,
    # 4 .. 4+|J_h|-1: u_j, 4+|J_h| .. 4+|J_h|+|I_h|-1: v_i
    nJ = len(J_h)
    nI = len(I_h)
    src, snk, ell, r = 0, 1, 2, 3
    u_id = {j: 4 + idx for idx, j in enumerate(J_h)}
    v_id = {i: 4 + nJ + idx for idx, i in enumerate(I_h)}
    din = Dinic(4 + nJ + nI)
    INF = 10**15

    # Pre-route tau on e* = (ell, r) by reducing ell supply and r demand by tau
    din.add_edge(src, ell, L - tau)
    for j in J_h:
        din.add_edge(src, u_id[j], N[j])
    din.add_edge(r, snk, R - tau)
    for i in I_h:
        din.add_edge(v_id[i], snk, O[i])

    handles = {}
    handles[('ell', 'r')] = din.add_edge(ell, r, INF)
    for i in I_h:
        handles[('ell', ('v', i))] = din.add_edge(ell, v_id[i], INF)
    for j in J_h:
        handles[(('u', j), 'r')] = din.add_edge(u_id[j], r, INF)
    for j in J_h:
        for i in I_h:
            if (i, j) not in H:
                handles[(('u', j), ('v', i))] = din.add_edge(u_id[j], v_id[i], INF)

    need = (L - tau) + sum(N[j] for j in J_h)
    got = din.max_flow(src, snk)
    assert got == need, f"Backbone flow infeasible: got={got}, need={need}"

    f = {}
    for key, h in handles.items():
        val = din.edge_flow(h)
        if key == ('ell', 'r'):
            val += tau
        f[key] = val
    return f, L, R


def balanced_bisect_step(p, q, S_sizes, T_sizes, H, w, d, tau, T_thresh):
    """
    Execute one balanced bisection step: split (w, tau) into (w1, w2)
    with tau(w1) >= k1 = tau // 2 and tau(w2) >= k2 = tau - k1,
    using y_max maximizing total forward flow W_y over P(N).
    """
    k1 = tau // 2
    k2 = tau - k1
    O_v, N_v, O, N, W = cluster_totals(p, q, S_sizes, T_sizes, w)
    tau_chk, I_h, J_h, oracle_calls = compute_tau_and_low_support(p, q, S_sizes, T_sizes, H, w, T_thresh)
    assert tau_chk == tau, f"tau mismatch: {tau_chk} != {tau}"
    assert len(I_h) < p and len(J_h) < q, f"Non-proper support: |I_h|={len(I_h)}/{p}, |J_h|={len(J_h)}/{q}"

    def bounds(val):
        lo = (k1 * val) // tau
        hi = (k1 * val + tau - 1) // tau
        return lo, hi

    # Build bounded circulation network N with lower/upper bounds and cost -1 on W_y arcs!
    # Standard lower-bound transformation:
    # For arc (u, v) with [lo, hi] and cost c:
    #   add residual arc (u, v) with cap (hi - lo), cost c
    #   balance[u] -= lo, balance[v] += lo
    # To avoid negative-cost cycles (actually we maximize W_y, i.e., minimize -W_y on return arcs):
    # Pre-saturate negative-cost arcs to their upper bound hi:
    #   add backward arc (v, u) with cap (hi - lo), cost +1!
    #   balance[u] -= hi, balance[v] += hi
    # Then ALL arc costs are >= 0 (0 or +1), so NO negative cycles ever exist!

    nodes = {}

    def nid(name):
        if name not in nodes:
            nodes[name] = len(nodes)
        return nodes[name]

    # Collect arcs: list of (u, v, lo, hi, neg_cost, tag)
    arcs = []

    # 1. Original arcs A: (S_i_a, T_j_b)
    for (i, a, j, b), val in w.items():
        if val > 0:
            lo, hi = bounds(val)
            arcs.append((nid(('S', i, a)), nid(('T', j, b)), lo, hi, False, ('A', i, a, j, b)))

    # 2. Source routers r_i^+ -> (S, i, a)
    for i in range(p):
        for a in range(S_sizes[i]):
            lo, hi = bounds(O_v[i][a])
            arcs.append((nid(('r+', i)), nid(('S', i, a)), lo, hi, False, None))

    # 3. Sink routers (T, j, b) -> r_j^-
    for j in range(q):
        for b in range(T_sizes[j]):
            lo, hi = bounds(N_v[j][b])
            arcs.append((nid(('T', j, b)), nid(('r-', j)), lo, hi, False, None))

    # 4. Return network
    I_set = set(I_h)
    J_set = set(J_h)
    if not I_h:
        # F = empty: single link (h_in, h_out) with cost -1 (maximizing W_y)
        for j in range(q):
            lo, hi = bounds(N[j])
            arcs.append((nid(('r-', j)), nid('h_in'), lo, hi, False, None))
        lo, hi = bounds(W)
        arcs.append((nid('h_in'), nid('h_out'), lo, hi, True, None))
        for i in range(p):
            lo, hi = bounds(O[i])
            arcs.append((nid('h_out'), nid(('r+', i)), lo, hi, False, None))
    else:
        f_B, L, R = solve_backbone_flow(I_h, J_h, H, O, N, W, tau)
        for j in range(q):
            lo, hi = bounds(N[j])
            if j in J_set:
                # r_j^- -> u_j carries part of W_y; give it cost -1
                arcs.append((nid(('r-', j)), nid(('u', j)), lo, hi, True, None))
            else:
                arcs.append((nid(('r-', j)), nid('h_in'), lo, hi, False, None))
        # h_in -> ell carries remaining L part of W_y; give it cost -1
        lo, hi = bounds(L)
        arcs.append((nid('h_in'), nid('ell'), lo, hi, True, None))
        # Backbone B arcs
        for (u_key, v_key), val in f_B.items():
            lo, hi = bounds(val)
            arcs.append((nid(u_key), nid(v_key), lo, hi, False, None))
        # r -> h_out
        lo, hi = bounds(R)
        arcs.append((nid('r'), nid('h_out'), lo, hi, False, None))
        # v_i -> r_i^+ (i in I_h) and h_out -> r_i^+ (i not in I_h)
        for i in range(p):
            lo, hi = bounds(O[i])
            src_node = nid(('v', i)) if i in I_set else nid('h_out')
            arcs.append((src_node, nid(('r+', i)), lo, hi, False, None))

    num_nodes = len(nodes)
    ss = num_nodes
    tt = num_nodes + 1
    mcf = MinCostFlow(num_nodes + 2)
    bal = [0] * num_nodes
    orig_handles = {}

    for u, v, lo, hi, neg_cost, tag in arcs:
        cap = hi - lo
        if neg_cost:
            # Pre-saturate to hi; residual backward arc (v, u) has cost +1
            bal[u] -= hi
            bal[v] += hi
            if cap > 0:
                mcf.add_edge(v, u, cap, 1)
        else:
            bal[u] -= lo
            bal[v] += lo
            h = mcf.add_edge(u, v, cap, 0) if cap > 0 else None
            if tag is not None:
                orig_handles[tag] = (lo, h)

    need = 0
    for u in range(num_nodes):
        if bal[u] > 0:
            mcf.add_edge(ss, u, bal[u], 0)
            need += bal[u]
        elif bal[u] < 0:
            mcf.add_edge(u, tt, -bal[u], 0)

    got, _ = mcf.solve(ss, tt, need)
    assert got == need, f"Circulation infeasible: got={got}, need={need}"

    w1 = {}
    w2 = {}
    for (i, a, j, b), val in w.items():
        if val > 0:
            lo, h = orig_handles[('A', i, a, j, b)]
            y_val = lo + (mcf.edge_flow(h) if h is not None else 0)
            assert 0 <= y_val <= val
            if y_val > 0:
                w1[(i, a, j, b)] = y_val
            if val - y_val > 0:
                w2[(i, a, j, b)] = val - y_val

    # Verify W_y >= (k1/tau) * W!
    W1 = sum(w1.values())
    assert W1 * tau >= k1 * W, f"y_max failed W_y >= (k1/tau)*W: {W1}*{tau} < {k1}*{W}"

    return w1, w2, oracle_calls, len(I_h) > 0


def recursive_pack(p, q, S_sizes, T_sizes, H, w, d, tau, stop_at_tau2=False):
    """
    Recursively bisect w using balanced bisection.
    If stop_at_tau2=False: returns list of tau dijoins (each a dict of positive weights).
    If stop_at_tau2=True: returns list of (sub_w, sub_tau) with sub_tau in {1, 2}.
    """
    if tau == 1:
        return [(w, 1)] if stop_at_tau2 else [w]
    if stop_at_tau2 and tau == 2:
        return [(w, 2)]
    T_thresh = choose_threshold(d, q, tau)
    w1, w2, calls, used_B = balanced_bisect_step(p, q, S_sizes, T_sizes, H, w, d, tau, T_thresh)
    k1 = tau // 2
    k2 = tau - k1
    # Verify actual min-dicuts of w1 and w2!
    t1, _, _, c1 = compute_tau_and_low_support(p, q, S_sizes, T_sizes, H, w1, None)
    t2, _, _, c2 = compute_tau_and_low_support(p, q, S_sizes, T_sizes, H, w2, None)
    assert t1 >= k1, f"Bisection left failed: tau(w1)={t1} < k1={k1} (tau={tau})"
    assert t2 >= k2, f"Bisection right failed: tau(w2)={t2} < k2={k2} (tau={tau})"
    stats['bisections'] += 1
    stats['oracle_calls'] += calls + c1 + c2
    if used_B:
        stats['backbone_used'] += 1
    else:
        stats['backbone_empty'] += 1
    left = recursive_pack(p, q, S_sizes, T_sizes, H, w1, d, k1, stop_at_tau2)
    right = recursive_pack(p, q, S_sizes, T_sizes, H, w2, d, k2, stop_at_tau2)
    return left + right


# ---------------------------------------------------------------------------
# 4. Adversarial Instance Generator (forcing low cuts, non-chordal H, clusters)
# ---------------------------------------------------------------------------

def make_adversarial_instance(rng, p, q, d, target_tau, multi_cluster=True, force_low=True):
    """Build a direct K_{p,q} - H instance with Delta(H) <= d and nontrivial low cuts."""
    H = set()
    degS = [0] * p
    degT = [0] * q
    # First plant a non-chordal crown / disjoint bicliques to stress overlap
    if force_low and p >= d + 2 and q >= d + 2:
        # Plant a (d+2) x (d+2) crown complement or K_{d,d} + overlapping star
        if rng.random() < 0.5:
            # Disjoint K_{d,d} blocks
            blocks = min(p // d, q // d, 3)
            for b in range(blocks):
                for i in range(b * d, (b + 1) * d):
                    for j in range(b * d, (b + 1) * d):
                        H.add((i, j))
                        degS[i] += 1
                        degT[j] += 1
        else:
            # Crown-like overlapping deletion
            m = min(p, q, d + 2)
            for i in range(m):
                for offset in range(d):
                    j = (i + offset) % m
                    H.add((i, j))
                    degS[i] += 1
                    degT[j] += 1
    # Fill additional random edges in H up to degree d
    pairs = [(i, j) for i in range(p) for j in range(q) if (i, j) not in H]
    rng.shuffle(pairs)
    for i, j in pairs:
        if degS[i] < d and degT[j] < d and rng.random() < 0.7:
            H.add((i, j))
            degS[i] += 1
            degT[j] += 1

    S_sizes = [rng.randint(1, 2) if (multi_cluster and i < 3) else 1 for i in range(p)]
    T_sizes = [rng.randint(1, 2) if (multi_cluster and j < 3) else 1 for j in range(q)]

    # Assign weights: if force_low, concentrate weights outside a chosen biclique's cut
    # Pick a deletion biclique (I0, J0) to make tight/low
    w = {}
    I0 = set(range(min(d, p)))
    J0 = set(j for j in range(q) if all((i, j) in H for i in I0))
    if not J0:
        # fallback: pick one vertex i0 and its H-neighbors
        i0 = 0
        I0 = {i0}
        J0 = {j for j in range(q) if (i0, j) in H}

    if force_low and I0 and J0:
        # Heavy arcs from S\I0 to J0 and from I0 to T\J0; sparse arcs in (S\I0) x (T\J0)
        for i in range(p):
            for a in range(S_sizes[i]):
                for j in range(q):
                    if (i, j) in H:
                        continue
                    for b in range(T_sizes[j]):
                        if (i not in I0) and (j not in J0):
                            w[(i, a, j, b)] = 0
                        else:
                            w[(i, a, j, b)] = rng.randint(1, max(2, target_tau))
        # Ensure every vertex in S\I0 has >= target_tau into J0, and T\J0 has >= target_tau from I0
        for i in range(p):
            for a in range(S_sizes[i]):
                cur = sum(w.get((i, a, j, b), 0) for j in range(q) if (i, j) not in H for b in range(T_sizes[j]))
                if cur < target_tau:
                    cands = [(j, b) for j in (J0 if i not in I0 else range(q)) if (i, j) not in H for b in range(T_sizes[j])]
                    if not cands:
                        cands = [(j, b) for j in range(q) if (i, j) not in H for b in range(T_sizes[j])]
                    j, b = rng.choice(cands)
                    w[(i, a, j, b)] = w.get((i, a, j, b), 0) + (target_tau - cur)
        for j in range(q):
            for b in range(T_sizes[j]):
                cur = sum(w.get((i, a, j, b), 0) for i in range(p) if (i, j) not in H for a in range(S_sizes[i]))
                if cur < target_tau:
                    cands = [(i, a) for i in (I0 if j not in J0 else range(p)) if (i, j) not in H for a in range(S_sizes[i])]
                    if not cands:
                        cands = [(i, a) for i in range(p) if (i, j) not in H for a in range(S_sizes[i])]
                    i, a = rng.choice(cands)
                    w[(i, a, j, b)] = w.get((i, a, j, b), 0) + (target_tau - cur)
        # Add exact target_tau weight across (S\I0) x (T\J0)
        cross = [(i, a, j, b) for i in range(p) if i not in I0 for a in range(S_sizes[i])
                 for j in range(q) if j not in J0 and (i, j) not in H for b in range(T_sizes[j])]
        for _ in range(target_tau):
            e = rng.choice(cross)
            w[e] = w.get(e, 0) + 1
    else:
        for i in range(p):
            for a in range(S_sizes[i]):
                for j in range(q):
                    if (i, j) in H:
                        continue
                    for b in range(T_sizes[j]):
                        w[(i, a, j, b)] = rng.randint(0, 2)
        for i in range(p):
            for a in range(S_sizes[i]):
                cur = sum(w.get((i, a, j, b), 0) for j in range(q) if (i, j) not in H for b in range(T_sizes[j]))
                if cur < target_tau:
                    cands = [(j, b) for j in range(q) if (i, j) not in H for b in range(T_sizes[j])]
                    j, b = rng.choice(cands)
                    w[(i, a, j, b)] = w.get((i, a, j, b), 0) + (target_tau - cur)
        for j in range(q):
            for b in range(T_sizes[j]):
                cur = sum(w.get((i, a, j, b), 0) for i in range(p) if (i, j) not in H for a in range(S_sizes[i]))
                if cur < target_tau:
                    cands = [(i, a) for i in range(p) if (i, j) not in H for a in range(S_sizes[i])]
                    i, a = rng.choice(cands)
                    w[(i, a, j, b)] = w.get((i, a, j, b), 0) + (target_tau - cur)

    # Top up any biclique cut that fell below target_tau
    while True:
        O_v, N_v, O, N, W = cluster_totals(p, q, S_sizes, T_sizes, w)
        worst = target_tau
        worst_pair = None
        for (i, j) in H:
            m_ij = forced_edge_min_cut(p, q, H, O, N, W, i, j)
            if m_ij < worst:
                worst = m_ij
                worst_pair = (i, j)
        if worst >= target_tau:
            break
        # Add weight to a random arc outside N_H(j0) x N_H(i0)
        i0, j0 = worst_pair
        cands = [(i, a, j, b) for i in range(p) if (i, j0) not in H for a in range(S_sizes[i])
                 for j in range(q) if (i0, j) not in H and (i, j) not in H for b in range(T_sizes[j])]
        e = rng.choice(cands)
        w[e] = w.get(e, 0) + (target_tau - worst)

    # Clean zero entries
    w = {k: v for k, v in w.items() if v > 0}
    tau_actual, _, _, _ = compute_tau_and_low_support(p, q, S_sizes, T_sizes, H, w, None)
    return S_sizes, T_sizes, H, w, tau_actual


# ---------------------------------------------------------------------------
# 5. Main Verification Suite
# ---------------------------------------------------------------------------

stats = {'bisections': 0, 'oracle_calls': 0, 'backbone_used': 0, 'backbone_empty': 0}


def p2_formula(d, q):
    T2 = min(2 * q - 4 * d, 4 * d)
    return ((T2 - 1 - d) * (2 * d + T2 - 1) + d) // (2 * (T2 - 1 - 2 * d)) + 1


def p3_formula(d):
    if d == 1:
        return 6
    if d == 2:
        return 9
    return (7 * d + 3) // 2


def main():
    t0 = time.time()
    rng = random.Random(20261226)

    # === CHECK 1: Algebraic Certification across 1 <= d <= 500 ===
    for d in range(1, 501):
        q_min = (10 * d) // 3 + 1
        p3 = p3_formula(d)
        # Check Theorem 1: p2(q, d) >= p3(d) for all q in [q_min, 4d + 1]
        for q in range(q_min, 4 * d + 2):
            p = p2_formula(d, q)
            assert p >= p3, f"p2 < p3 at d={d}, q={q}"
            T2 = min(2 * q - 4 * d, 4 * d)
            assert T2 >= 2 * d + 2
            assert 2 * q - 2 * d - (T2 - 1) > 2 * d
            t2 = 2 * p - 2 * d - T2 + 1
            assert (T2 - 1 - d) * t2 - d > 2 * d * p
        # Check Theorem 2: p3(d) and q_min for tau = 3, 5, 7, 9, 101
        t3_q = 3 * q_min - 7 * d
        t3_p = 3 * p3 - 7 * d
        assert t3_q > 3 * d and (3 * d - 1) * t3_p - d > 3 * d * p3
        t5_q = 5 * q_min - 11 * d - 2
        t5_p = 5 * p3 - 11 * d - 2
        assert t5_q > 5 * d and 3 * t5_p - 2 > 5 * p3
        t7_q = 7 * q_min - 13 * d - 4
        t7_p = 7 * p3 - 13 * d - 4
        assert t7_q > 7 * d and (3 * d - 1) * t7_p - d > 7 * d * p3
        for tau in (9, 11, 101):
            tq = tau * q_min - tau * d - (6 * d + tau - 3)
            tp = tau * p3 - tau * d - (6 * d + tau - 3)
            assert tq > tau * d and 2 * tp - 2 > tau * p3
        # Check Theorem 3: even tau >= 4 at p = q = 3d + 1
        pe = 3 * d + 1
        for tau in (4, 6, 8, 100):
            te = tau * pe - tau * d - (4 * d + tau - 2)
            assert te > tau * d and 3 * d * te - d > d * tau * pe

    print("[PASS] Check 1: Algebraic certification for all 1 <= d <= 500 (Theorems 1, 2, 3).")

    # === CHECK 2: Theorem 1 — Full constructive packing below q < 4d ===
    thm1_cases = [
        (1, 6, 4, [2, 3, 4, 5, 7, 8]),
        (2, 15, 7, [2, 3, 4, 5, 7, 9]),
        (3, 16, 11, [2, 3, 4, 5, 7]),
        (4, 23, 14, [2, 3, 4, 5]),
        (5, 32, 17, [2, 3, 5]),
        (5, 26, 18, [2, 3, 4]),
    ]
    total_dijoins_packed = 0
    total_thm1_instances = 0
    exhaustive_biclique_audits = 0

    for d, p, q, taus in thm1_cases:
        assert q < 4 * d or (d == 1 and q == 4)
        assert p == p2_formula(d, q)
        for target_tau in taus:
            for force_low in (True, False):
                S_sz, T_sz, H, w, tau = make_adversarial_instance(rng, p, q, d, target_tau, multi_cluster=True, force_low=force_low)
                dijoins = recursive_pack(p, q, S_sz, T_sz, H, w, d, tau, stop_at_tau2=False)
                assert len(dijoins) == tau
                # Verify sum of dijoins == w and every dijoin has min-dicut >= 1
                acc = {}
                for dj in dijoins:
                    for e, val in dj.items():
                        acc[e] = acc.get(e, 0) + val
                    t_dj, _, _, _ = compute_tau_and_low_support(p, q, S_sz, T_sz, H, dj, None)
                    assert t_dj >= 1, f"Packed dijoin missed a dicut! d={d}, p={p}, q={q}, tau={tau}"
                assert acc == w, "Packed dijoins do not sum to w!"
                # On small instances, cross-check oracle against exhaustive maximal biclique enumeration
                if d <= 2:
                    bics = enumerate_maximal_bicliques(p, q, H)
                    O_v, N_v, O, N, W = cluster_totals(p, q, S_sz, T_sz, w)
                    min_b = min((W - sum(O[i] for i in I) - sum(N[j] for j in J) for I, J in bics), default=W)
                    min_v = min(min(min(row) for row in O_v), min(min(row) for row in N_v))
                    assert min(min_b, min_v) == tau
                    exhaustive_biclique_audits += len(bics)
                total_dijoins_packed += tau
                total_thm1_instances += 1

    print(f"[PASS] Check 2: Theorem 1 (q < 4d) — {total_thm1_instances} instances, {total_dijoins_packed} dijoins packed, {exhaustive_biclique_audits} exhaustive biclique audits.")

    # === CHECK 3: Theorem 2 — 3.5d symmetric & (3.33d, 3.5d) asymmetric bisection to tau <= 2 ===
    thm2_cases = [
        (1, 6, 4, [3, 5, 7, 9]),
        (2, 9, 7, [3, 4, 5, 7, 9]),
        (2, 9, 9, [3, 5, 7, 11]),
        (3, 12, 11, [3, 4, 5, 7, 9]),
        (3, 12, 12, [3, 5, 7]),
        (4, 15, 14, [3, 4, 5, 7]),
        (5, 19, 17, [3, 5, 7]),
    ]
    total_thm2_instances = 0
    total_tau2_leaves = 0
    for d, p, q, taus in thm2_cases:
        assert q >= (10 * d) // 3 + 1 and p >= p3_formula(d)
        for target_tau in taus:
            S_sz, T_sz, H, w, tau = make_adversarial_instance(rng, p, q, d, target_tau, multi_cluster=True, force_low=True)
            leaves = recursive_pack(p, q, S_sz, T_sz, H, w, d, tau, stop_at_tau2=True)
            acc = {}
            tau_sum = 0
            for sub_w, sub_t in leaves:
                assert sub_t in (1, 2)
                t_chk, _, _, _ = compute_tau_and_low_support(p, q, S_sz, T_sz, H, sub_w, None)
                assert t_chk >= sub_t
                tau_sum += sub_t
                if sub_t == 2:
                    total_tau2_leaves += 1
                for e, val in sub_w.items():
                    acc[e] = acc.get(e, 0) + val
            assert acc == w and tau_sum == tau
            total_thm2_instances += 1

    print(f"[PASS] Check 3: Theorem 2 (3.5d reduction to tau=2) — {total_thm2_instances} instances reduced to {total_tau2_leaves} verified tau=2 leaves.")

    # === CHECK 4: Theorem 3 — Exact 3d + 1 symmetric even-tau >= 4 bisection ===
    thm3_cases = [
        (1, 4, 4, [4, 6, 8, 12]),
        (2, 7, 7, [4, 6, 8, 16]),
        (3, 10, 10, [4, 6, 8, 12]),
        (4, 13, 13, [4, 6, 8]),
        (5, 16, 16, [4, 8]),
    ]
    total_thm3_instances = 0
    for d, p, q, taus in thm3_cases:
        assert p == 3 * d + 1 and q == 3 * d + 1
        for target_tau in taus:
            S_sz, T_sz, H, w, tau = make_adversarial_instance(rng, p, q, d, target_tau, multi_cluster=True, force_low=True)
            if tau % 2 == 1:
                # Ensure even tau by doubling if needed (rare)
                w = {k: 2 * v for k, v in w.items()}
                tau *= 2
            T_thresh = 4 * d + tau - 1
            w1, w2, calls, used_B = balanced_bisect_step(p, q, S_sz, T_sz, H, w, d, tau, T_thresh)
            t1, _, _, _ = compute_tau_and_low_support(p, q, S_sz, T_sz, H, w1, None)
            t2, _, _, _ = compute_tau_and_low_support(p, q, S_sz, T_sz, H, w2, None)
            assert t1 >= tau // 2 and t2 >= tau // 2
            # Verify sum == w
            acc = dict(w1)
            for e, val in w2.items():
                acc[e] = acc.get(e, 0) + val
            assert acc == w
            total_thm3_instances += 1

    print(f"[PASS] Check 4: Theorem 3 (3d+1 even-tau bisection) — {total_thm3_instances} instances verified.")

    # === CHECK 5: Theorem 4 — Submodular tight-shore collapse at p = q = 2d + 2 ===
    collapse_checked = 0
    for d in (2, 3):
        p = q = 2 * d + 2
        for _ in range(15):
            S_sz, T_sz, H, w, tau = make_adversarial_instance(rng, p, q, d, 2, multi_cluster=False, force_low=True)
            bics = enumerate_maximal_bicliques(p, q, H)
            O_v, N_v, O, N, W = cluster_totals(p, q, S_sz, T_sz, w)
            tight = [(I, J) for I, J in bics if W - sum(O[i] for i in I) - sum(N[j] for j in J) == tau]
            if tight:
                I_u = set().union(*(I for I, _ in tight))
                J_u = set().union(*(J for _, J in tight))
                I_i = set(tight[0][0]).intersection(*(I for I, _ in tight))
                J_i = set(tight[0][1]).intersection(*(J for _, J in tight))
                assert len(I_u) <= d and len(J_u) <= d and len(I_i) >= 1 and len(J_i) >= 1
                # Check U_min and U_max are tight!
                assert W - sum(O[i] for i in I_u) - sum(N[j] for j in J_i) == tau
                assert W - sum(O[i] for i in I_i) - sum(N[j] for j in J_u) == tau
                collapse_checked += 1

    print(f"[PASS] Check 5: Theorem 4 (submodular tight-shore collapse at 2d+2) — {collapse_checked} nontrivial tight sublattices audited.")
    elapsed = time.time() - t0
    print(f"\nSUMMARY: bisections={stats['bisections']} (backbone_used={stats['backbone_used']}, empty={stats['backbone_empty']}), oracle_calls={stats['oracle_calls']}")
    print(f"ALL_CHECKS_PASSED in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
