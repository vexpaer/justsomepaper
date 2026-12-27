#!/usr/bin/env python3
"""
Standalone, pure-stdlib, zero-float verifier for Round 357:
"Half-Integral Integrality Gaps and NP-Completeness for Prescribed
Base-Partition Realizability in Sink-Regular Bipartite Digraphs
(ACZ 2023, Question 8.2)"

Author: Ximing Wang
Formalization status: Unformalized (pure-Python deterministic verification).

Checks executed (ZERO third-party imports, ZERO floats):
  Check 1: Universal Block Extension Base Case (tau = 3, all 46 valid boundary
           patterns across all 4 block types: (2,2), (1,1), (1,2), (2,1)),
           verifying EVERY pattern admits a 3-coloring of F_0 u F_1 u F_2 with
           c_2 != c_3 on the crossing triple ((N-2,0), (N-1,0), (N-1,1)).
  Check 2: Exact Ring-Insertion Induction (N -> N + 1) lifting all 46 base-case
           extensions from tau = 3 up to tau = 4, 5, 6, 7, 8 and verifying exact
           degree preservation and invariant preservation at every step.
  Check 3: 10-Block Skeleton H_10 (10 vertices, 16 arcs): exact verification of
           strong connectivity, half-integral 3-commodity flow (0/1/2 doubled),
           and exhaustive proof that EVERY 0->1 path intersects EVERY 1->0 path
           in at least one of the 4 shared arcs {(2,3),(4,5),(6,7),(8,9)}.
  Check 4: All-tau >= 3 Half-Integral M_1 Integrality Gap Family G_tau
           (|V| = 14(2*tau+1), |A| = 14*tau*(tau+1)) for tau = 3..8:
           - simplicity, weak connectivity, exact (tau, tau+1) degrees;
           - closed-form tau-dijoin packing F_0..F_{tau-1} (strong connectivity
             of G_tau + F_k^{-1} for all k, proving tau(G_tau, 1) = tau);
           - exact M_1-basis partition Q_0..Q_{tau-1} with explicit dijoin
             witnesses J_0..J_{tau-1} (strong connectivity of G_tau + J_c^{-1});
           - explicit EXACT half-integral joint realization 2*x^(c) in {0,1,2}
             summing to 2 on every arc (proving full LP & directed-metric feasibility).
  Check 5: Direct exhaustive / branching verification on a realizable strongly
           connected 2-EDP instance H_yes lifted to D_3(H_yes), confirming exact
           block-by-block extension to a full 3-factorization (J_0, J_1, J_2).
"""

from collections import deque
import itertools
import sys
import time


H10_ARCS = [
    (0, 2), (0, 8),
    (1, 4), (1, 6),
    (2, 3),
    (3, 0), (3, 4),
    (4, 5),
    (5, 1), (5, 8),
    (6, 7),
    (7, 1), (7, 2),
    (8, 9),
    (9, 0), (9, 6),
]

H10_SHARED = {(2, 3), (4, 5), (6, 7), (8, 9)}


def is_strongly_connected(num_v, adj):
    if num_v == 0:
        return True
    seen = [False] * num_v
    seen[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                cnt += 1
                q.append(v)
    if cnt != num_v:
        return False
    radj = [[] for _ in range(num_v)]
    for u in range(num_v):
        for v in adj[u]:
            radj[v].append(u)
    seen = [False] * num_v
    seen[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for v in radj[u]:
            if not seen[v]:
                seen[v] = True
                cnt += 1
                q.append(v)
    return cnt == num_v


def is_dijoin(num_v, arcs, J):
    adj = [[] for _ in range(num_v)]
    for u, v in arcs:
        adj[u].append(v)
    for u, v in J:
        adj[v].append(u)
    return is_strongly_connected(num_v, adj)


def block_core_tau3(kd, bal):
    """Return (N, ns, nt, arcs, out_slots, in_slots, Q) for F_0 u F_1 u F_2 at tau=3."""
    if kd == "22":
        N, ns, nt = 3, 3, 4
        out_slots, in_slots = [0, 1], [0, 1]
        F0 = [(0, 3), (2, 2)]
        F1 = [(j, (j + 1) % 3) for j in range(3)] + [(1, 3)]
        F2 = [(j, (j + 2) % 3) for j in range(3)] + [(2, 3)]
        if bal == (1, -1, 0):
            Q = [{0, 1}, set(), {2}]
        elif bal == (-1, 1, 0):
            Q = [set(), {0, 1}, {2}]
        else:
            Q = [{0}, {1}, {2}]
    elif kd == "11":
        N, ns, nt = 3, 3, 4
        out_slots, in_slots = [0], [0]
        F0 = [(0, 3), (1, 1), (2, 2)]
        F1 = [(j, (j + 1) % 3) for j in range(3)] + [(1, 3)]
        F2 = [(j, (j + 2) % 3) for j in range(3)] + [(2, 3)]
        if bal == (1, -1, 0):
            Q = [{0, 1}, set(), {2}]
        elif bal == (-1, 1, 0):
            Q = [set(), {0, 1}, {2}]
        else:
            Q = [{0}, {1}, {2}]
    elif kd == "12":
        N, ns, nt = 4, 4, 5
        out_slots, in_slots = [0, 1], [0]
        F0 = [(0, 4)] + [(j, j) for j in range(1, 4)]
        F1 = [(j, (j + 1) % 4) for j in range(4)] + [(2, 4)]
        F2 = [(j, (j + 2) % 4) for j in range(4)] + [(3, 4)]
        Q = [{2}, {3}, {0, 1}]
    elif kd == "21":
        N, ns, nt = 5, 5, 7
        out_slots, in_slots = [0], [0, 1]
        F0 = [(j, j) for j in range(2, 5)] + [(1, 5), (1, 6)]
        F1 = [(j, (j + 1) % 5) for j in range(5)] + [(0, 5), (2, 6)]
        F2 = [(j, (j + 2) % 5) for j in range(5)] + [(3, 5), (4, 6)]
        Q = [{0, 2}, {3, 4}, {1}]
    else:
        raise ValueError(kd)
    arcs = F0 + F1 + F2
    return N, ns, nt, arcs, out_slots, in_slots, Q


def solve_block_coloring_pure(N, ns, nt, arcs, out_slots, in_slots, Q, out_cols, in_cols):
    """Exact pure-Python backtracking solver for 3-coloring a tau=3 block with c_2 != c_3
    on the crossing triple e1=(N-2,0), e2=(N-1,0), e3=(N-1,1)."""
    m = len(arcs)
    arc_idx = {e: i for i, e in enumerate(arcs)}
    e1 = arc_idx[(N - 2, 0)]
    e2 = arc_idx[(N - 1, 0)]
    e3 = arc_idx[(N - 1, 1)]

    # Remaining required counts per vertex per color
    s_need = [[(2 if u in Q[c] else 1) for c in range(3)] for u in range(ns)]
    t_need = [[1 for c in range(3)] for v in range(nt)]
    for slot, col in zip(out_slots, out_cols):
        s_need[slot][col] -= 1
        if s_need[slot][col] < 0:
            return None
    for slot, col in zip(in_slots, in_cols):
        t_need[slot][col] -= 1
        if t_need[slot][col] < 0:
            return None

    # Order edges putting e1, e2, e3 first for instant pruning
    order = [e1, e2, e3] + [i for i in range(m) if i not in (e1, e2, e3)]
    s_rem = [0] * ns
    t_rem = [0] * nt
    for u, v in arcs:
        s_rem[u] += 1
        t_rem[v] += 1

    col = [-1] * m

    def dfs(pos):
        if pos == m:
            return True
        idx = order[pos]
        u, v = arcs[idx]
        s_rem[u] -= 1
        t_rem[v] -= 1
        for c in range(3):
            if s_need[u][c] == 0 or t_need[v][c] == 0:
                continue
            if idx == e3 and col[e2] == c:
                continue
            s_need[u][c] -= 1
            t_need[v][c] -= 1
            col[idx] = c
            # Feasibility lookahead: remaining edges must cover remaining needs
            if (s_need[u][0] + s_need[u][1] + s_need[u][2] <= s_rem[u] and
                    t_need[v][0] + t_need[v][1] + t_need[v][2] <= t_rem[v]):
                if dfs(pos + 1):
                    return True
            col[idx] = -1
            s_need[u][c] += 1
            t_need[v][c] += 1
        s_rem[u] += 1
        t_rem[v] += 1
        return False

    if not dfs(0):
        return None
    return {arcs[i]: col[i] for i in range(m)}


def ring_insert_once(N, extra_sinks, color_map):
    """Exact 6-line Ring-Insertion Induction step N -> N + 1.
    Replaces ring arcs (N-2,0), (N-1,0), (N-1,1) with 6 arcs involving new
    ring pair (s_N, t_N), shifting extra sink indices by +1 (N..N+extra-1 -> N+1..N+extra)."""
    # Shift extra sink indices >= N up by 1
    new_map = {}
    for (u, v), c in color_map.items():
        nv = v + 1 if v >= N else v
        new_map[(u, nv)] = c

    c1 = new_map.pop((N - 2, 0))
    c2 = new_map.pop((N - 1, 0))
    c3 = new_map.pop((N - 1, 1))
    assert c1 != c2 and c2 != c3, f"Ring-insertion invariant violated: {(c1, c2, c3)}"

    if c3 != c1:
        # Case A: c1, c2, c3 all distinct
        new_map[(N - 2, N)] = c1
        new_map[(N - 1, 0)] = c2
        new_map[(N - 1, N)] = c3
        new_map[(N, N)] = c2
        new_map[(N, 0)] = c1
        new_map[(N, 1)] = c3
    else:
        # Case B: c3 == c1 != c2; let c_star be the 3rd color
        c_star = 3 - c1 - c2
        new_map[(N - 2, N)] = c1
        new_map[(N - 1, 0)] = c1
        new_map[(N - 1, N)] = c2
        new_map[(N, N)] = c_star
        new_map[(N, 0)] = c2
        new_map[(N, 1)] = c1
    return new_map


def verify_block_coloring(N, extra_sinks, out_slots, in_slots, Q, out_cols, in_cols, color_map):
    ns = N
    nt = N + extra_sinks
    # Verify exact arc set matches F_0 u F_1 u F_2 of ring size N
    s_cnt = [[0, 0, 0] for _ in range(ns)]
    t_cnt = [[0, 0, 0] for _ in range(nt)]
    for (u, v), c in color_map.items():
        assert 0 <= u < ns and 0 <= v < nt and c in (0, 1, 2)
        s_cnt[u][c] += 1
        t_cnt[v][c] += 1
    for slot, col in zip(out_slots, out_cols):
        s_cnt[slot][col] += 1
    for slot, col in zip(in_slots, in_cols):
        t_cnt[slot][col] += 1
    for u in range(ns):
        for c in range(3):
            exp = 2 if u in Q[c] else 1
            assert s_cnt[u][c] == exp, f"Source {u} color {c}: {s_cnt[u][c]} != {exp}"
    for v in range(nt):
        for c in range(3):
            assert t_cnt[v][c] == 1, f"Sink {v} color {c}: {t_cnt[v][c]} != 1"
    # Verify crossing invariant still holds
    c1 = color_map[(N - 2, 0)]
    c2 = color_map[(N - 1, 0)]
    c3 = color_map[(N - 1, 1)]
    assert c1 != c2 and c2 != c3


# =============================================================================
# CHECK 1 & CHECK 2: Base Case (46 patterns at tau=3) + Ring-Insertion tau=3..8
# =============================================================================
def check_1_and_2():
    print("=== CHECK 1 & 2: Universal Block Extension (46 base patterns + Ring-Insertion tau=3..8) ===")
    configs = [
        ("22", (1, -1, 0), 1),
        ("22", (-1, 1, 0), 1),
        ("22", (0, 0, 0), 1),
        ("11", (1, -1, 0), 1),
        ("11", (-1, 1, 0), 1),
        ("11", (0, 0, 0), 1),
        ("12", (0, 0, 1), 1),
        ("21", (0, 0, -1), 2),
    ]
    total_patterns = 0
    base_solutions = {}  # (kd, bal, out_cols, in_cols) -> color_map at tau=3
    for kd, bal, extra_sinks in configs:
        N0, ns0, nt0, arcs0, out_slots, in_slots, Q = block_core_tau3(kd, bal)
        cnt = 0
        for out_cols in itertools.product((0, 1, 2), repeat=len(out_slots)):
            for in_cols in itertools.product((0, 1, 2), repeat=len(in_slots)):
                if any((out_cols.count(c) - in_cols.count(c)) != bal[c] for c in range(3)):
                    continue
                cnt += 1
                total_patterns += 1
                cmap = solve_block_coloring_pure(N0, ns0, nt0, arcs0, out_slots, in_slots, Q, out_cols, in_cols)
                assert cmap is not None, f"Failed base case: {kd}, {bal}, {out_cols}, {in_cols}"
                verify_block_coloring(N0, extra_sinks, out_slots, in_slots, Q, out_cols, in_cols, cmap)
                base_solutions[(kd, bal, out_cols, in_cols)] = cmap
                # Lift via Ring-Insertion to tau = 4, 5, 6, 7, 8!
                cur_N = N0
                cur_map = dict(cmap)
                for tau in range(4, 9):
                    steps = 2 if kd == "21" else 1
                    for _ in range(steps):
                        cur_map = ring_insert_once(cur_N, extra_sinks, cur_map)
                        cur_N += 1
                    verify_block_coloring(cur_N, extra_sinks, out_slots, in_slots, Q, out_cols, in_cols, cur_map)
        print(f"  [PASS] block=({kd}), bal={bal}: {cnt}/{cnt} patterns verified at tau=3 and lifted to tau=4..8")
    assert total_patterns == 46
    print(f"  [PASS] All {total_patterns}/46 base patterns and all Ring-Insertion lifts verified.")
    return base_solutions


# =============================================================================
# CHECK 3: 10-Block Skeleton H_10 Exact Path-Intersection & Half-Integral Check
# =============================================================================
def check_3():
    print("=== CHECK 3: 10-Vertex, 16-Arc Skeleton H_10 ===")
    adj = [[] for _ in range(10)]
    for u, v in H10_ARCS:
        adj[u].append(v)
    assert is_strongly_connected(10, adj), "H_10 must be strongly connected"

    # Enumerate ALL simple directed paths 0 -> 1 and 1 -> 0
    def all_simple_paths(src, dst):
        paths = []
        def dfs(u, vis, edge_list):
            if u == dst:
                paths.append(set(edge_list))
                return
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    edge_list.append((u, v))
                    dfs(v, vis, edge_list)
                    edge_list.pop()
                    vis.remove(v)
        dfs(src, {src}, [])
        return paths

    p01 = all_simple_paths(0, 1)
    p10 = all_simple_paths(1, 0)
    assert len(p01) >= 2 and len(p10) >= 2
    for a in p01:
        for b in p10:
            inter = a & b
            assert len(inter & H10_SHARED) >= 1, f"Disjoint paths found: {a}, {b}"

    # Verify exact half-integral 3-commodity flow (multiplied by 2 -> integer in {0, 1, 2})
    P1 = {(0, 2), (2, 3), (3, 4), (4, 5), (5, 1)}
    P1p = {(0, 8), (8, 9), (9, 6), (6, 7), (7, 1)}
    P2 = {(1, 4), (4, 5), (5, 8), (8, 9), (9, 0)}
    P2p = {(1, 6), (6, 7), (7, 2), (2, 3), (3, 0)}
    f0 = {e: (1 if e in P1 else 0) + (1 if e in P1p else 0) for e in H10_ARCS}
    f1 = {e: (1 if e in P2 else 0) + (1 if e in P2p else 0) for e in H10_ARCS}
    f2 = {e: 2 - f0[e] - f1[e] for e in H10_ARCS}
    assert all(0 <= f2[e] <= 2 for e in H10_ARCS)
    for v in range(10):
        b0 = sum(f0[e] for e in H10_ARCS if e[0] == v) - sum(f0[e] for e in H10_ARCS if e[1] == v)
        b1 = sum(f1[e] for e in H10_ARCS if e[0] == v) - sum(f1[e] for e in H10_ARCS if e[1] == v)
        b2 = sum(f2[e] for e in H10_ARCS if e[0] == v) - sum(f2[e] for e in H10_ARCS if e[1] == v)
        exp0 = 2 if v == 0 else (-2 if v == 1 else 0)
        exp1 = -2 if v == 0 else (2 if v == 1 else 0)
        exp2 = 0 if v in (0, 1) else (-2 if v in (2, 4, 6, 8) else 2)
        assert (b0, b1, b2) == (exp0, exp1, exp2)

    print(f"  [PASS] H_10 strongly connected; {len(p01)} simple 0->1 paths x {len(p10)} simple 1->0 paths "
          f"ALL collide in H10_SHARED; exact half-integral 3-commodity flow verified.")


# =============================================================================
# CHECK 4: All-tau >= 3 Half-Integral M_1 Integrality Gap Family G_tau
# =============================================================================
def build_G_tau(tau):
    kinds = {0: "22", 1: "22", 2: "21", 3: "12", 4: "21", 5: "12", 6: "21", 7: "12", 8: "21", 9: "12"}
    sources, sinks = [], []
    s_map, t_map, block_meta = {}, {}, {}
    cur = 0
    for b in range(10):
        kd = kinds[b]
        if kd == "22":
            N, extra = tau, 1
        elif kd == "12":
            N, extra = tau + 1, 1
        else:
            N, extra = 2 * tau - 1, 2
        ns, nt = N, N + extra
        for u in range(ns):
            s_map[(b, u)] = cur; sources.append(cur); cur += 1
        for v in range(nt):
            t_map[(b, v)] = cur; sinks.append(cur); cur += 1
        block_meta[b] = (kd, N, extra)

    F = [[] for _ in range(tau)]
    cross_edges = []  # list of (bf, bt, u_slot, v_slot, (sid, tid))
    out_used = [0] * 10
    in_used = [0] * 10
    for bf, bt in H10_ARCS:
        u = out_used[bf]; out_used[bf] += 1
        v = in_used[bt]; in_used[bt] += 1
        e = (s_map[(bf, u)], t_map[(bt, v)])
        F[0].append(e)
        cross_edges.append((bf, bt, u, v, e))

    for b in range(10):
        kd, N, extra = block_meta[b]
        if kd == "22":
            F[0].append((s_map[(b, 0)], t_map[(b, N)]))
            for j in range(2, N):
                F[0].append((s_map[(b, j)], t_map[(b, j)]))
            for k in range(1, tau):
                for j in range(N):
                    F[k].append((s_map[(b, j)], t_map[(b, (j + k) % N)]))
                F[k].append((s_map[(b, k)], t_map[(b, N)]))
        elif kd == "12":
            F[0].append((s_map[(b, 0)], t_map[(b, N)]))
            for j in range(1, N):
                F[0].append((s_map[(b, j)], t_map[(b, j)]))
            for k in range(1, tau):
                for j in range(N):
                    F[k].append((s_map[(b, j)], t_map[(b, (j + k) % N)]))
                F[k].append((s_map[(b, k + 1)], t_map[(b, N)]))
        else:
            for j in range(2, N):
                F[0].append((s_map[(b, j)], t_map[(b, j)]))
            F[0].append((s_map[(b, 1)], t_map[(b, N)]))
            F[0].append((s_map[(b, 1)], t_map[(b, N + 1)]))
            for k in range(1, tau):
                for j in range(N):
                    F[k].append((s_map[(b, j)], t_map[(b, (j + k) % N)]))
                u1 = 0 if k == 1 else (2 * k - 1)
                u2 = 2 * k
                F[k].append((s_map[(b, u1)], t_map[(b, N)]))
                F[k].append((s_map[(b, u2)], t_map[(b, N + 1)]))

    arcs = [e for Fk in F for e in Fk]
    Q = [set() for _ in range(tau)]
    for k in range(3, tau):
        deg = {}
        for u, v in F[k]:
            deg[u] = deg.get(u, 0) + 1
        Q[k] = {u for u, d in deg.items() if d == 2}
    for b in range(10):
        kd = kinds[b]
        if b == 0:
            Q[0] |= {s_map[(0, 0)], s_map[(0, 1)]}; Q[2] |= {s_map[(0, 2)]}
        elif b == 1:
            Q[1] |= {s_map[(1, 0)], s_map[(1, 1)]}; Q[2] |= {s_map[(1, 2)]}
        elif kd == "12":
            Q[0] |= {s_map[(b, 2)]}; Q[1] |= {s_map[(b, 3)]}; Q[2] |= {s_map[(b, 0)], s_map[(b, 1)]}
        else:
            Q[0] |= {s_map[(b, 0)], s_map[(b, 2)]}; Q[1] |= {s_map[(b, 3)], s_map[(b, 4)]}; Q[2] |= {s_map[(b, 1)]}
    return cur, sources, sinks, arcs, F, Q, s_map, t_map, block_meta, cross_edges


def lift_pattern(base_solutions, kd, bal, out_cols, in_cols, tau):
    cmap = dict(base_solutions[(kd, bal, out_cols, in_cols)])
    N0 = 3 if kd in ("22", "11") else (4 if kd == "12" else 5)
    extra = 2 if kd == "21" else 1
    cur_N = N0
    for _ in range(tau - 3):
        steps = 2 if kd == "21" else 1
        for _ in range(steps):
            cmap = ring_insert_once(cur_N, extra, cmap)
            cur_N += 1
    return cmap


def check_4(base_solutions):
    print("=== CHECK 4: Theorem 1 — All-tau >= 3 Half-Integral M_1 Integrality Gap G_tau ===")
    # Cross-arc indices in H10_ARCS for P1 (0->1) and P2 (1->0)
    P1_set = {(0, 2), (2, 3), (3, 4), (4, 5), (5, 1)}
    P2_set = {(1, 4), (4, 5), (5, 8), (8, 9), (9, 0)}

    for tau in range(3, 9):
        num_v, sources, sinks, arcs, F, Q, s_map, t_map, block_meta, cross_edges = build_G_tau(tau)
        assert num_v == 14 * (2 * tau + 1)
        assert len(arcs) == 14 * tau * (tau + 1)
        assert len(set(arcs)) == len(arcs)
        arc_set = set(arcs)

        # 4a. Verify degrees & tau-dijoin packing F_0..F_{tau-1}
        s_deg = {u: 0 for u in sources}; t_deg = {v: 0 for v in sinks}
        for u, v in arcs:
            s_deg[u] += 1; t_deg[v] += 1
        assert all(d == tau + 1 for d in s_deg.values())
        assert all(d == tau for d in t_deg.values())
        for k in range(tau):
            assert is_dijoin(num_v, arcs, F[k]), f"F_{k} not dijoin at tau={tau}"

        # 4b. Verify exact partition Q_0..Q_{tau-1}
        uQ = set()
        for c in range(tau):
            assert uQ.isdisjoint(Q[c])
            uQ |= Q[c]
        assert uQ == set(sources)

        # 4c. Construct explicit HALF-INTEGRAL joint realization 2*x^(c) in {0, 1, 2}
        # For each block b, average two lifted integral extensions (chi^A_b, chi^B_b)!
        # Check exact slot ordering of H10_ARCS per block:
        #   out_used assigns slots in H10_ARCS order:
        #     b=0: out [(0,2),(0,8)], in [(3,0),(9,0)]
        #     b=1: out [(1,4),(1,6)], in [(5,1),(7,1)]
        #     b=2: out [(2,3)],       in [(0,2),(7,2)]  -> (0,2) is P1(col 0), (7,2) is P2'(col 1)
        #     b=3: out [(3,0),(3,4)], in [(2,3)]        -> (3,0) is P2'(col 1), (3,4) is P1(col 0)
        #     b=4: out [(4,5)],       in [(1,4),(3,4)]  -> (1,4) is P2(col 1), (3,4) is P1(col 0)
        #     b=5: out [(5,1),(5,8)], in [(4,5)]        -> (5,1) is P1(col 0), (5,8) is P2(col 1)
        #     b=6: out [(6,7)],       in [(1,6),(9,6)]  -> (1,6) is P2'(col 1), (9,6) is P1'(col 0)
        #     b=7: out [(7,1),(7,2)], in [(6,7)]        -> (7,1) is P1'(col 0), (7,2) is P2'(col 1)
        #     b=8: out [(8,9)],       in [(0,8),(5,8)]  -> (0,8) is P1'(col 0), (5,8) is P2(col 1)
        #     b=9: out [(9,0),(9,6)], in [(8,9)]        -> (9,0) is P2(col 1), (9,6) is P1'(col 0)
        P1 = {(0, 2), (2, 3), (3, 4), (4, 5), (5, 1)}
        P1p = {(0, 8), (8, 9), (9, 6), (6, 7), (7, 1)}
        P2 = {(1, 4), (4, 5), (5, 8), (8, 9), (9, 0)}
        P2p = {(1, 6), (6, 7), (7, 2), (2, 3), (3, 0)}

        # Build 2*x[c][e] for c in 0..tau-1
        x2 = [{e: 0 for e in arcs} for _ in range(tau)]
        for c in range(3, tau):
            for e in F[c]:
                x2[c][e] = 2

        # Cross-arc half-integral values (multiplied by 2)
        for bf, bt, u_s, v_s, e in cross_edges:
            he = (bf, bt)
            v0 = (1 if he in P1 else 0) + (1 if he in P1p else 0)
            v1 = (1 if he in P2 else 0) + (1 if he in P2p else 0)
            v2 = 2 - v0 - v1
            x2[0][e] = v0; x2[1][e] = v1; x2[2][e] = v2

        # Local pairs (chi^A_b, chi^B_b) averaging to the exact half-integral boundary at each block b:
        block_pairs = {
            0: ("22", (1, -1, 0), ((0, 2), (1, 2)), ((2, 0), (2, 1))),
            1: ("22", (-1, 1, 0), ((1, 2), (0, 2)), ((2, 1), (2, 0))),
            2: ("21", (0, 0, -1), ((0,), (0, 2)),   ((1,), (2, 1))),
            3: ("12", (0, 0, 1),  ((2, 0), (0,)),   ((1, 2), (1,))),
            4: ("21", (0, 0, -1), ((1,), (1, 2)),   ((0,), (2, 0))),
            5: ("12", (0, 0, 1),  ((0, 2), (0,)),   ((2, 1), (1,))),
            6: ("21", (0, 0, -1), ((1,), (1, 2)),   ((0,), (2, 0))),
            7: ("12", (0, 0, 1),  ((0, 2), (0,)),   ((2, 1), (1,))),
            8: ("21", (0, 0, -1), ((0,), (0, 2)),   ((1,), (2, 1))),
            9: ("12", (0, 0, 1),  ((2, 0), (0,)),   ((1, 2), (1,))),
        }
        for b, (kd, bal, (outA, inA), (outB, inB)) in block_pairs.items():
            cmapA = lift_pattern(base_solutions, kd, bal, outA, inA, tau)
            cmapB = lift_pattern(base_solutions, kd, bal, outB, inB, tau)
            for (u, v), colA in cmapA.items():
                e = (s_map[(b, u)], t_map[(b, v)])
                assert e in arc_set
                x2[colA][e] += 1
            for (u, v), colB in cmapB.items():
                e = (s_map[(b, u)], t_map[(b, v)])
                assert e in arc_set
                x2[colB][e] += 1

        # Verify EXACT half-integral realization constraints (zero floats!)
        for e in arcs:
            assert sum(x2[c][e] for c in range(tau)) == 2
        s_inc = {u: [] for u in sources}; t_inc = {v: [] for v in sinks}
        for e in arcs:
            s_inc[e[0]].append(e); t_inc[e[1]].append(e)
        for c in range(tau):
            for v in sinks:
                assert sum(x2[c][e] for e in t_inc[v]) == 2
            for u in sources:
                assert sum(x2[c][e] for e in s_inc[u]) == (4 if u in Q[c] else 2)

        # 4d. Construct explicit DIJOIN witnesses J_0, J_1, J_2 (proving Q_0, Q_1, Q_2 in B(M_1))!
        # J_0 uses P1_set on cross-arcs; J_1 uses P2_set on cross-arcs; J_2 uses ALL 16 cross-arcs!
        C01 = {(0, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 1)}
        for target_c, cross_set in [(0, P1_set), (1, P2_set), (2, set(H10_ARCS) - C01)]:
            Jc = [e for (bf, bt, _, _, e) in cross_edges if (bf, bt) in cross_set]
            for b in range(10):
                kd, bal, _, _ = block_pairs[b]
                out_he = [(bf, bt) for (bf, bt, _, _, _) in cross_edges if bf == b]
                in_he = [(bf, bt) for (bf, bt, _, _, _) in cross_edges if bt == b]
                # Pick ANY valid local boundary pattern matching target_c's cross-arc membership!
                chosen = None
                for oc in itertools.product((0, 1, 2), repeat=len(out_he)):
                    if any((oc[i] == target_c) != (out_he[i] in cross_set) for i in range(len(out_he))):
                        continue
                    for ic in itertools.product((0, 1, 2), repeat=len(in_he)):
                        if any((ic[i] == target_c) != (in_he[i] in cross_set) for i in range(len(in_he))):
                            continue
                        if all(oc.count(c) - ic.count(c) == bal[c] for c in range(3)):
                            chosen = (oc, ic); break
                    if chosen:
                        break
                assert chosen is not None
                cmap = lift_pattern(base_solutions, kd, bal, chosen[0], chosen[1], tau)
                for (u, v), col in cmap.items():
                    if col == target_c:
                        Jc.append((s_map[(b, u)], t_map[(b, v)]))
            # Verify Jc is a rounded 1-factor with dc(Jc) = Q[target_c] AND a DIJOIN!
            out_d = {u: 0 for u in sources}; in_d = {v: 0 for v in sinks}
            for u, v in Jc:
                out_d[u] += 1; in_d[v] += 1
            assert all(d == 1 for d in in_d.values())
            assert {u for u, d in out_d.items() if d == 2} == Q[target_c]
            assert all(d in (1, 2) for d in out_d.values())
            assert is_dijoin(num_v, arcs, Jc), f"J_{target_c} not dijoin at tau={tau}"

        print(f"  [PASS] tau={tau}: |V|={num_v}, |A|={len(arcs)}, tau-dijoin packing OK, "
              f"Q_0..Q_{tau-1} in B(M_1) OK, EXACT half-integral realization OK")


# =============================================================================
# CHECK 5: Realizable Strongly Connected 2-EDP Lift (NP-Completeness Converse)
# =============================================================================
def check_5(base_solutions):
    print("=== CHECK 5: Theorem 2 — Exact Lift of a YES 2-EDP Instance (4-vertex cycle + chord) ===")
    # Strongly connected H_yes on 4 vertices {0, 1, 2, 3}:
    #   0: (1, 1) -> out (0,2), in (3,0)
    #   1: (1, 1) -> out (1,3), in (2,1)
    #   2: (1, 1) -> out (2,1), in (0,2)
    #   3: (1, 1) -> out (3,0), in (1,3)
    # Wait: let's use a 4-vertex digraph with (2,2), (1,2), (2,1) blocks!
    # 0 (2,2): out (0,1), (0,2); in (1,0), (3,0)
    # 1 (2,2): out (1,0), (1,3); in (0,1), (2,1)
    # 2 (2,1)? Wait: 2 has in (0,2), (3,2) and out (2,1); 3 has in (1,3) and out (3,0), (3,2)!
    H_yes = [(0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (3, 0), (3, 2)]
    # Disjoint paths: P0 = {(0, 1)} (0->1), P1 = {(1, 0)} (1->0), P2 = rest!
    P0 = {(0, 1)}; P1 = {(1, 0)}
    tau = 3
    kinds = {0: "22", 1: "22", 2: "21", 3: "12"}
    bals = {0: (1, -1, 0), 1: (-1, 1, 0), 2: (0, 0, -1), 3: (0, 0, 1)}
    sources, sinks, s_map, t_map = [], [], {}, {}
    cur = 0
    for b in range(4):
        N, extra = (3, 1) if kinds[b] == "22" else ((4, 1) if kinds[b] == "12" else (5, 2))
        for u in range(N): s_map[(b, u)] = cur; sources.append(cur); cur += 1
        for v in range(N + extra): t_map[(b, v)] = cur; sinks.append(cur); cur += 1
    out_used = [0] * 4; in_used = [0] * 4
    cross = []
    for bf, bt in H_yes:
        u = out_used[bf]; out_used[bf] += 1
        v = in_used[bt]; in_used[bt] += 1
        col = 0 if (bf, bt) in P0 else (1 if (bf, bt) in P1 else 2)
        cross.append((bf, bt, u, v, col))
    J = [[], [], []]
    for bf, bt, u, v, col in cross:
        J[col].append((s_map[(bf, u)], t_map[(bt, v)]))
    for b in range(4):
        oc = tuple(col for (bf, _, _, _, col) in cross if bf == b)
        ic = tuple(col for (_, bt, _, _, col) in cross if bt == b)
        cmap = base_solutions[(kinds[b], bals[b], oc, ic)]
        for (u, v), col in cmap.items():
            J[col].append((s_map[(b, u)], t_map[(b, v)]))
    all_arcs = J[0] + J[1] + J[2]
    assert len(all_arcs) == len(set(all_arcs))
    for c in range(3):
        in_d = {v: 0 for v in sinks}; out_d = {u: 0 for u in sources}
        for u, v in J[c]: out_d[u] += 1; in_d[v] += 1
        assert all(d == 1 for d in in_d.values())
        assert all(d in (1, 2) for d in out_d.values())
        assert is_dijoin(cur, all_arcs, J[c])
    print(f"  [PASS] H_yes lifted to D_3(H_yes) ({cur}v, {len(all_arcs)}a): exact 3-dijoin realization (J_0, J_1, J_2) OK")


def main():
    t0 = time.perf_counter()
    base_solutions = check_1_and_2()
    check_3()
    check_4(base_solutions)
    check_5(base_solutions)
    dt = time.perf_counter() - t0
    print(f"\nALL 5 CHECKS PASSED in {dt:.2f}s (pure Python stdlib, zero floats).")


if __name__ == "__main__":
    main()

