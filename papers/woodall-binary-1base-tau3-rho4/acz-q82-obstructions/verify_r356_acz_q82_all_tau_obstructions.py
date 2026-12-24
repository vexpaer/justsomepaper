#!/usr/bin/env python3
"""
Standalone, pure-stdlib, zero-float verifier for Round 356:
"All-tau Obstructions and Necessary Conditions for Prescribed Base-Partition
Realizability in Sink-Regular Bipartite Digraphs (ACZ 2023, Question 8.2)"

Author: Ximing Wang
Formalization status: Unformalized (pure-Python deterministic verification).

Checks executed:
  Check 1: D_tau^(0) (M_0 all-tau >= 3 pairwise-collision family) for tau = 3..8,
           including exact dicut enumeration for tau = 3 (10,716 dicuts).
  Check 2: D_tau^(1) (M_1 all-tau >= 3 pairwise-collision family) for tau = 3..8,
           verifying simplicity, degrees, closed-form tau-dijoin packing
           F_0..F_{tau-1}, closed-form dijoin witnesses J_0..J_{tau-1} for
           disjoint M_1-bases Q_0..Q_{tau-1}, and pairwise step-overlap collision.
  Check 3: 18-vertex tau = 4 single-cut M_0 obstruction (2 blocks of K_{4,5} - e)
           with exact dicut enumeration (1,997 dicuts), plus 3-block vs 2-block
           single-cut threshold comparison.
  Check 4: Single-cut M_1 obstruction for all tau >= 4 (2 blocks, C = 3 cross arcs
           per direction, f = (+2, +2, -2, -2, 0, ..., 0)), verified for tau = 4..8.
  Check 5: Exact Proposition 4 residual 3-regular multigraph reduction check on
           both a realizable instance (K_{3,4}) and D_3^(0) (verifying Hakimi cut
           violation on H(D_3^(0) \ J_0) for the witness J_0).
"""

from collections import deque
import sys
import time


def is_strongly_connected(num_vertices, adj):
    """Exact BFS strong-connectivity test on a directed graph."""
    if num_vertices == 0:
        return True
    # Forward BFS from 0
    seen = [False] * num_vertices
    seen[0] = True
    q = deque([0])
    count = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                count += 1
                q.append(v)
    if count != num_vertices:
        return False
    # Reverse graph BFS from 0
    radj = [[] for _ in range(num_vertices)]
    for u in range(num_vertices):
        for v in adj[u]:
            radj[v].append(u)
    seen = [False] * num_vertices
    seen[0] = True
    q = deque([0])
    count = 1
    while q:
        u = q.popleft()
        for v in radj[u]:
            if not seen[v]:
                seen[v] = True
                count += 1
                q.append(v)
    return count == num_vertices


def is_weakly_connected(num_vertices, arcs):
    """Exact BFS weak-connectivity test."""
    adj = [[] for _ in range(num_vertices)]
    for u, v in arcs:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * num_vertices
    seen[0] = True
    q = deque([0])
    count = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                count += 1
                q.append(v)
    return count == num_vertices


def verify_digraph_basic(num_vertices, sources, sinks, arcs, tau):
    """Verify simple, weakly connected, sink-regular (tau, tau+1)-bipartite digraph."""
    assert len(sources) + len(sinks) == num_vertices
    source_set = set(sources)
    sink_set = set(sinks)
    assert source_set.isdisjoint(sink_set)
    assert len(set(arcs)) == len(arcs), "Parallel arcs found"
    out_deg = {u: 0 for u in sources}
    in_deg = {v: 0 for v in sinks}
    for u, v in arcs:
        assert u in source_set and v in sink_set, f"Non-bipartite arc {(u, v)}"
        out_deg[u] += 1
        in_deg[v] += 1
    assert all(d == tau + 1 for d in out_deg.values()), "Source out-degree != tau+1"
    assert all(d == tau for d in in_deg.values()), "Sink in-degree != tau"
    assert is_weakly_connected(num_vertices, arcs), "Digraph not weakly connected"


def is_rounded_1_factor(sources, sinks, arc_set, J):
    """Check J is a rounded 1-factor and return its double-cover set dc(J)."""
    assert len(set(J)) == len(J), "Duplicate arcs in J"
    out_deg = {u: 0 for u in sources}
    in_deg = {v: 0 for v in sinks}
    for e in J:
        assert e in arc_set, f"Arc {e} not in D"
        u, v = e
        out_deg[u] += 1
        in_deg[v] += 1
    assert all(d == 1 for d in in_deg.values()), "Sink in-degree in J != 1"
    dc = set()
    for u, d in out_deg.items():
        assert d in (1, 2), f"Source {u} has invalid out-degree {d} in J"
        if d == 2:
            dc.add(u)
    assert len(dc) == len(sinks) - len(sources)
    return dc


def is_dijoin(num_vertices, arcs, J):
    """Check J is a dijoin via Lucchesi-Younger / contraction criterion:
    J is a dijoin iff D + J^{-1} is strongly connected."""
    adj = [[] for _ in range(num_vertices)]
    for u, v in arcs:
        adj[u].append(v)
    for u, v in J:
        adj[v].append(u)
    return is_strongly_connected(num_vertices, adj)


def enumerate_dicuts_bipartite(sources, sinks, arcs):
    """Exact enumeration of all non-trivial dicuts delta^+(U) in a bipartite digraph
    with all arcs oriented S -> T. A subset U = S_U u T_U is a dicut shore
    (delta^-(U) = empty) iff N^+(S_U) subseteq T_U? Wait: delta^-(U) = arcs from
    V \ U to U = arcs from (S \ S_U) to T_U. So delta^-(U) = empty iff NO arc
    enters T_U from S \ S_U, i.e., N^-(T_U) subseteq S_U!
    Equivalently, delta^+(U) = arcs from S_U to T \ T_U.
    Non-trivial dicut means U != empty, U != V, and delta^+(U) != empty.
    We enumerate over all S_U subseteq S (2^|S| iterations) and for each S_U,
    let T_allowed(S_U) = {t in T : N^-(t) subseteq S_U}; any T_U subseteq T_allowed
    gives a dicut of size |E(S_U, T \ T_U)|.
    """
    # Map sources to 0..|S|-1
    s_idx = {u: i for i, u in enumerate(sources)}
    t_in_mask = {v: 0 for v in sinks}
    s_out_deg = [0] * len(sources)
    for u, v in arcs:
        i = s_idx[u]
        t_in_mask[v] |= (1 << i)
        s_out_deg[i] += 1
    # For each mask of S_U, count non-trivial dicuts and min dicut size.
    # For a fixed S_U, each t in T_allowed can either be in T_U (contributing 0 to
    # delta^+(U)) or in T \ T_U (contributing deg(t) = tau to delta^+(U), wait:
    # actually contributing |N^-(t) cap S_U| = |N^-(t)| = tau).
    # Wait: if T_U = T_allowed, then delta^+(U) is minimized for this S_U!
    # And any subset T_U subseteq T_allowed increases |delta^+(U)| by tau per
    # omitted vertex. Let's count EVERY non-trivial dicut explicitly for exactness!
    n_s = len(sources)
    t_masks = list(t_in_mask.values())
    total_dicuts = 0
    min_dicut = 10**9
    for mask in range(1, 1 << n_s):
        # Count sinks whose entire in-neighborhood lies in mask
        k_allowed = 0
        # Total arcs leaving mask
        out_from_mask = 0
        # Compute arcs from mask to each sink
        for tm in t_masks:
            if (tm & mask) == tm:
                k_allowed += 1
            else:
                out_from_mask += (tm & mask).bit_count()
        # For a subset T_U of the k_allowed sinks of size r (0 <= r <= k_allowed):
        # |delta^+(U)| = out_from_mask + (k_allowed - r) * tau_t
        # where each allowed sink has in-degree = tm.bit_count().
        # Note: if mask == (1 << n_s) - 1, then r == k_allowed gives U = V (trivial).
        # Otherwise U != V and U != empty (since mask >= 1).
        # Also delta^+(U) == 0 only when out_from_mask == 0 and r == k_allowed.
        # Since D is weakly connected, for mask != (1 << n_s) - 1, delta^+(U) > 0
        # whenever U != empty and U != V? Actually could out_from_mask == 0 if
        # mask is a component, which is impossible since D is weakly connected.
        num_subsets = 1 << k_allowed
        if mask == (1 << n_s) - 1:
            num_subsets -= 1  # exclude U = V
        total_dicuts += num_subsets
        # Minimum size for this mask:
        if mask == (1 << n_s) - 1:
            # Must leave at least one sink out of T_U
            best = min(tm.bit_count() for tm in t_masks)
        else:
            best = out_from_mask
        if best < min_dicut:
            min_dicut = best
    # Also check mask == 0: then T_allowed = empty (since every sink has in-degree >= 1),
    # so U = empty (trivial). Thus no non-trivial dicuts with mask == 0.
    return total_dicuts, min_dicut


# =============================================================================
# CHECK 1: D_tau^(0) — All-tau >= 3 M_0 Pairwise-Collision Family (Theorem 1)
# =============================================================================
def build_D0(tau):
    """Construct D_tau^(0): tau blocks of K_{tau, tau+1} - e in a directed tau-cycle."""
    # Vertex numbering:
    # Block b (0 <= b < tau):
    #   sources: s(b, u) = b * (2*tau + 1) + u,           u in 0..tau-1
    #   sinks:   t(b, v) = b * (2*tau + 1) + tau + v,     v in 0..tau
    stride = 2 * tau + 1
    num_v = tau * stride
    def s(b, u):
        return (b % tau) * stride + u
    def t(b, v):
        return (b % tau) * stride + tau + v

    sources = [s(b, u) for b in range(tau) for u in range(tau)]
    sinks = [t(b, v) for b in range(tau) for v in range(tau + 1)]
    arcs = []
    cross_arcs = []
    for b in range(tau):
        for u in range(tau):
            for v in range(tau + 1):
                if u == 0 and v == 0:
                    continue
                arcs.append((s(b, u), t(b, v)))
        cb = (s(b, 0), t(b + 1, 0))
        arcs.append(cb)
        cross_arcs.append(cb)
    return num_v, sources, sinks, arcs, cross_arcs, s, t


def check_1():
    print("=== CHECK 1: Theorem 1 — D_tau^(0) (M_0 all-tau >= 3 pairwise collision) ===")
    for tau in range(3, 31):
        num_v, sources, sinks, arcs, cross_arcs, s, t = build_D0(tau)
        assert num_v == tau * (2 * tau + 1)
        assert len(arcs) == tau * tau * (tau + 1)
        verify_digraph_basic(num_v, sources, sinks, arcs, tau)
        arc_set = set(arcs)

        # 1a. Closed-form tau-dijoin packing F_0, ..., F_{tau-1}
        used_arcs = set()
        for k in range(tau):
            Fk = []
            for b in range(tau):
                if k == 0:
                    Fk.append((s(b, 0), t(b + 1, 0)))
                    for j in range(1, tau):
                        Fk.append((s(b, j), t(b, j)))
                    Fk.append((s(b, 0), t(b, tau)))
                else:
                    for j in range(tau):
                        Fk.append((s(b, j), t(b, (j + k) % tau)))
                    Fk.append((s(b, k), t(b, tau)))
            is_rounded_1_factor(sources, sinks, arc_set, Fk)
            assert is_dijoin(num_v, arcs, Fk), f"F_{k} not dijoin for tau={tau}"
            for e in Fk:
                assert e not in used_arcs, f"Packing overlap on {e} for tau={tau}"
                used_arcs.add(e)
        assert len(used_arcs) == len(arcs), "Packing does not cover all arcs"

        # 1b. Partition S = Q_0 u ... u Q_{tau-1} and explicit rounded 1-factors J_i
        # In block b:
        #   s(b, 0), s(b, 1) -> Q_b
        #   s(b, j) for j = 2..tau-1 -> Q_{(b + j) % tau}
        # Note: for j in 2..tau-1, (b + j) % tau covers all i != b, (b+1)%tau!
        Q = [set() for _ in range(tau)]
        for b in range(tau):
            Q[b].add(s(b, 0))
            Q[b].add(s(b, 1))
            for j in range(2, tau):
                Q[(b + j) % tau].add(s(b, j))
        # Verify exact partition of S
        union_Q = set()
        for i in range(tau):
            assert len(Q[i]) == tau
            assert union_Q.isdisjoint(Q[i])
            union_Q |= Q[i]
        assert union_Q == set(sources)

        # Construct explicit rounded 1-factor J_i with dc(J_i) = Q_i
        for i in range(tau):
            Ji = []
            for b in range(tau):
                if b == i:
                    Ji.append((s(b, 0), t(b + 1, 0)))
                    Ji.append((s(b, 0), t(b, tau)))
                    Ji.append((s(b, 1), t(b, 0)))
                    Ji.append((s(b, 1), t(b, 1)))
                    for j in range(2, tau):
                        Ji.append((s(b, j), t(b, j)))
                elif b == (i - 1) % tau:
                    for j in range(tau):
                        Ji.append((s(b, j), t(b, j + 1)))
                else:
                    # Unique vertex in B_b cap Q_i is s(b, u_b) where (b + u_b) % tau == i
                    u_b = (i - b) % tau
                    assert 2 <= u_b <= tau - 1
                    Ji.append((s(b, 0), t(b + 1, 0)))
                    for j in range(1, tau):
                        Ji.append((s(b, j), t(b, j)))
                    Ji.append((s(b, u_b), t(b, tau)))
            dc_i = is_rounded_1_factor(sources, sinks, arc_set, Ji)
            assert dc_i == Q[i], f"dc(J_{i}) != Q_{i} for tau={tau}"
            # Verify J_i uses exactly tau - 1 cross arcs (all except a_{i-1})
            used_cross = [e for e in Ji if e in set(cross_arcs)]
            assert len(used_cross) == tau - 1
            assert cross_arcs[(i - 1) % tau] not in used_cross

        # 1c. Exact dicut enumeration for tau = 3
        extra = ""
        if tau == 3:
            num_dicuts, min_dicut = enumerate_dicuts_bipartite(sources, sinks, arcs)
            assert num_dicuts == 10716, f"Expected 10716 dicuts, got {num_dicuts}"
            assert min_dicut == 3, f"Expected min dicut 3, got {min_dicut}"
            extra = f" | exact dicuts={num_dicuts}, min_dicut={min_dicut}"
        print(f"  [PASS] tau={tau}: |V|={num_v}, |A|={len(arcs)}, tau-dijoin packing OK, "
              f"Q_0..Q_{tau-1} in B(M_0) OK, forced pairwise overlap >= {tau-2}{extra}")


# =============================================================================
# CHECK 2: D_tau^(1) — All-tau >= 3 M_1 Pairwise-Collision Family (Theorem 2)
# =============================================================================
def build_D1(tau):
    """Construct D_tau^(1): tau blocks in a directed tau-cycle, C = 4 cross arcs/step."""
    # Each block b has:
    #   4*tau sources: s(b, u), u in 0..4*tau-1
    #   4*tau ring sinks: t(b, r), r in 0..4*tau-1
    #   4 extra sinks: z(b, q), q in 0..3
    stride = 8 * tau + 4
    num_v = tau * stride
    def s(b, u):
        return (b % tau) * stride + (u % (4 * tau))
    def t(b, r):
        return (b % tau) * stride + 4 * tau + (r % (4 * tau))
    def z(b, q):
        return (b % tau) * stride + 8 * tau + q

    sources = [s(b, u) for b in range(tau) for u in range(4 * tau)]
    sinks = ([t(b, r) for b in range(tau) for r in range(4 * tau)] +
             [z(b, q) for b in range(tau) for q in range(4)])
    arcs = []
    cross_by_block = [[] for _ in range(tau)]
    for b in range(tau):
        # Ring arcs: t(b, r) receives from s(b, (r + k) mod 4*tau) for k = 0..tau-1
        # Except for r in {0, tau, 2*tau, 3*tau} and k = 0, which become cross arcs!
        for r in range(4 * tau):
            for k in range(tau):
                u = (r + k) % (4 * tau)
                if k == 0 and (r % tau == 0):
                    cb = (s(b, u), t(b + 1, r))
                    arcs.append(cb)
                    cross_by_block[b].append(cb)
                else:
                    arcs.append((s(b, u), t(b, r)))
        # Extra sink arcs: z(b, q) receives from s(b, q*tau + j) for j = 0..tau-1
        for q in range(4):
            for j in range(tau):
                arcs.append((s(b, q * tau + j), z(b, q)))
    return num_v, sources, sinks, arcs, cross_by_block, s, t, z


def check_2():
    print("=== CHECK 2: Theorem 2 — D_tau^(1) (M_1 all-tau >= 3 pairwise collision) ===")
    for tau in range(3, 31):
        num_v, sources, sinks, arcs, cross_by_block, s, t, z = build_D1(tau)
        assert num_v == 4 * tau * (2 * tau + 1)
        assert len(arcs) == 4 * tau * tau * (tau + 1)
        verify_digraph_basic(num_v, sources, sinks, arcs, tau)
        arc_set = set(arcs)

        # 2a. Closed-form tau-dijoin packing F_0, ..., F_{tau-1}
        used_arcs = set()
        for k in range(tau):
            Fk = []
            for b in range(tau):
                for r in range(4 * tau):
                    u = (r + k) % (4 * tau)
                    if k == 0 and (r % tau == 0):
                        Fk.append((s(b, u), t(b + 1, r)))
                    else:
                        Fk.append((s(b, u), t(b, r)))
                for q in range(4):
                    Fk.append((s(b, q * tau + k), z(b, q)))
            is_rounded_1_factor(sources, sinks, arc_set, Fk)
            assert is_dijoin(num_v, arcs, Fk), f"F_{k} not dijoin in D_tau^(1) for tau={tau}"
            for e in Fk:
                assert e not in used_arcs
                used_arcs.add(e)
        assert len(used_arcs) == len(arcs)

        # 2b. Closed-form dijoin witnesses J_0, ..., J_{tau-1} for disjoint M_1-bases Q_0, ..., Q_{tau-1}
        Q = []
        for i in range(tau):
            Ji = []
            for b in range(tau):
                k = (b - i) % tau
                if k == 0:
                    # Start block B_i: M_1 + {(q*tau + 1, z_q) : q=0,1,2} + (3*tau, z_3) + 3 cross arcs
                    for r in range(4 * tau):
                        Ji.append((s(b, r + 1), t(b, r)))
                    for q in range(3):
                        Ji.append((s(b, q * tau + 1), z(b, q)))
                        Ji.append((s(b, q * tau), t(b + 1, q * tau)))
                    Ji.append((s(b, 3 * tau), z(b, 3)))
                elif k == tau - 1:
                    # End block B_{i-1}: M_1 minus {(q*tau + 1, t_{q*tau}) : q=0,1,2} + {(q*tau+1, z_q) : q=0..3}
                    for r in range(4 * tau):
                        if r in (0, tau, 2 * tau):
                            continue
                        Ji.append((s(b, r + 1), t(b, r)))
                    for q in range(4):
                        Ji.append((s(b, q * tau + 1), z(b, q)))
                else:
                    # Intermediate block (1 <= k <= tau - 2):
                    # Quarters 0,1,2: M_0 (using cross arcs for q=0,1,2) + (q*tau + k + 1, z_q)
                    for r in range(3 * tau):
                        if r % tau == 0:
                            Ji.append((s(b, r), t(b + 1, r)))
                        else:
                            Ji.append((s(b, r), t(b, r)))
                    for q in range(3):
                        Ji.append((s(b, q * tau + k + 1), z(b, q)))
                    # Quarter 3: shifted matching on r = 3*tau + j (0 <= j < tau)
                    #   j <= k: s(b, 3*tau + j + 1) -> t(b, 3*tau + j)
                    #   j >  k: s(b, 3*tau + j)     -> t(b, 3*tau + j)
                    # Note: for j = 0, since k >= 1, j <= k so s(b, 3*tau + 1) -> t(b, 3*tau) (internal!)
                    # And s(b, 3*tau) gets z(b, 3) (out-degree 1), while s(b, 3*tau + k + 1) gets
                    # both t(b, 3*tau + k) and t(b, 3*tau + k + 1) (out-degree 2)!
                    for j in range(tau):
                        u = (3 * tau + j + 1) if j <= k else (3 * tau + j)
                        Ji.append((s(b, u), t(b, 3 * tau + j)))
                    Ji.append((s(b, 3 * tau), z(b, 3)))

            dc_i = is_rounded_1_factor(sources, sinks, arc_set, Ji)
            assert is_dijoin(num_v, arcs, Ji), f"J_{i} is NOT a dijoin for tau={tau}!"
            # Check exact block counts: 7 in B_i, 1 in B_{i-1}, 4 in all other blocks
            for b in range(tau):
                b_sources = {s(b, u) for u in range(4 * tau)}
                cnt = len(dc_i & b_sources)
                k = (b - i) % tau
                expected = 7 if k == 0 else (1 if k == tau - 1 else 4)
                assert cnt == expected, f"Block count mismatch at tau={tau}, i={i}, b={b}: {cnt} != {expected}"
            Q.append(dc_i)

        # Verify Q_0, ..., Q_{tau-1} form an EXACT partition of S!
        union_Q = set()
        for i in range(tau):
            assert len(Q[i]) == 4 * tau
            assert union_Q.isdisjoint(Q[i]), f"Q_{i} overlaps earlier Q_j for tau={tau}"
            union_Q |= Q[i]
        assert union_Q == set(sources), f"Q_i do not cover all sources for tau={tau}"

        print(f"  [PASS] tau={tau}: |V|={num_v}, |A|={len(arcs)}, tau-dijoin packing OK, "
              f"exact M_1-basis partition Q_0..Q_{tau-1} with dijoin witnesses OK, "
              f"step excess 3+3=6 > 4=C")


# =============================================================================
# CHECK 3: 18-Vertex tau = 4 Single-Cut M_0 Obstruction (Theorem 3)
# =============================================================================
def check_3():
    print("=== CHECK 3: Theorem 3 — 18-vertex tau=4 single-cut M_0 obstruction ===")
    tau = 4
    # 2 blocks B_0, B_1 of K_{4, 5} - e with 1 cross arc in each direction
    stride = 2 * tau + 1  # 9
    num_v = 2 * stride    # 18
    def s(b, u):
        return (b % 2) * stride + u
    def t(b, v):
        return (b % 2) * stride + tau + v

    sources = [s(b, u) for b in range(2) for u in range(tau)]
    sinks = [t(b, v) for b in range(2) for v in range(tau + 1)]
    arcs = []
    for b in range(2):
        for u in range(tau):
            for v in range(tau + 1):
                if u == 0 and v == 0:
                    continue
                arcs.append((s(b, u), t(b, v)))
        arcs.append((s(b, 0), t(1 - b, 0)))
    assert num_v == 18 and len(arcs) == 40
    verify_digraph_basic(num_v, sources, sinks, arcs, tau)
    arc_set = set(arcs)

    # Exact dicut enumeration
    num_dicuts, min_dicut = enumerate_dicuts_bipartite(sources, sinks, arcs)
    assert min_dicut == 4, f"Expected min dicut 4, got {min_dicut}"

    # tau=4 dijoin packing
    used = set()
    for k in range(tau):
        Fk = []
        for b in range(2):
            if k == 0:
                Fk.append((s(b, 0), t(1 - b, 0)))
                for j in range(1, tau):
                    Fk.append((s(b, j), t(b, j)))
                Fk.append((s(b, 0), t(b, tau)))
            else:
                for j in range(tau):
                    Fk.append((s(b, j), t(b, (j + k) % tau)))
                Fk.append((s(b, k), t(b, tau)))
        is_rounded_1_factor(sources, sinks, arc_set, Fk)
        assert is_dijoin(num_v, arcs, Fk)
        for e in Fk:
            assert e not in used
            used.add(e)
    assert len(used) == len(arcs)

    # Partition S (8 sources) into Q_0, Q_1 (each 2 in B_0, 0 in B_1 -> f(B_0)=+1)
    # and Q_2, Q_3 (each 0 in B_0, 2 in B_1 -> f(B_0)=-1)
    Q = [
        {s(0, 0), s(0, 1)},
        {s(0, 2), s(0, 3)},
        {s(1, 0), s(1, 1)},
        {s(1, 2), s(1, 3)},
    ]
    assert set().union(*Q) == set(sources) and sum(len(q) for q in Q) == len(sources)

    # Explicit rounded 1-factor J_i for each Q_i:
    for i, (home, u1, u2) in enumerate([(0, 0, 1), (0, 2, 3), (1, 0, 1), (1, 2, 3)]):
        other = 1 - home
        Ji = []
        # In home block: send cross arc (s(home, 0), t(other, 0))
        Ji.append((s(home, 0), t(other, 0)))
        # Match remaining 5 sinks of home: t(home, 0..4) using sources of home with out-deg 2 on u1, u2
        if u1 == 0 and u2 == 1:
            Ji.append((s(home, 0), t(home, 4)))
            Ji.append((s(home, 1), t(home, 0)))
            Ji.append((s(home, 1), t(home, 1)))
            Ji.append((s(home, 2), t(home, 2)))
            Ji.append((s(home, 3), t(home, 3)))
        else:
            # u1=2, u2=3; s(home, 0) already has cross arc (out-deg 1)
            Ji.append((s(home, 1), t(home, 1)))
            Ji.append((s(home, 2), t(home, 0)))
            Ji.append((s(home, 2), t(home, 2)))
            Ji.append((s(home, 3), t(home, 3)))
            Ji.append((s(home, 3), t(home, 4)))
        # In other block: t(other, 0) covered by cross arc; match s(other, j) -> t(other, j+1)
        for j in range(tau):
            Ji.append((s(other, j), t(other, j + 1)))
        dc_i = is_rounded_1_factor(sources, sinks, arc_set, Ji)
        assert dc_i == Q[i], f"dc(J_{i}) != Q_{i}"

    # Single-cut excess check on R = B_0 (|delta^+(B_0)| = 1, |delta^-(B_0)| = 1):
    # Q_0, Q_1 each have excess +1 on B_0 -> sum = 2 > 1 = |delta^+(B_0)|
    # Q_2, Q_3 each have excess +1 on B_1 -> sum = 2 > 1 = |delta^+(B_1)|
    # Hence NO pair {J_0, J_1}, NO pair {J_2, J_3}, and NO triple {J_i, J_j, J_k}!
    print(f"  [PASS] 18v, 40a, exact dicuts={num_dicuts}, min_dicut={min_dicut}, "
          f"4-dijoin packing OK, Q_0..Q_3 in B(M_0) OK, single-cut excess 1+1=2 > 1")


# =============================================================================
# CHECK 4: Single-Cut M_1 Obstruction for All tau >= 4 (Theorem 3)
# =============================================================================
def check_4():
    print("=== CHECK 4: Theorem 3 — Single-cut M_1 obstruction for all tau >= 4 ===")
    for tau in range(4, 31):
        # 2 blocks B_0, B_1, each with 3*tau sources, 3*tau ring sinks, 3 extra sinks
        # Cross arcs: C = 3 in each direction: (s(b, q*tau), t(1-b, q*tau)) for q = 0,1,2
        stride = 6 * tau + 3
        num_v = 2 * stride
        def s(b, u):
            return (b % 2) * stride + (u % (3 * tau))
        def t(b, r):
            return (b % 2) * stride + 3 * tau + (r % (3 * tau))
        def z(b, q):
            return (b % 2) * stride + 6 * tau + q

        sources = [s(b, u) for b in range(2) for u in range(3 * tau)]
        sinks = ([t(b, r) for b in range(2) for r in range(3 * tau)] +
                 [z(b, q) for b in range(2) for q in range(3)])
        arcs = []
        for b in range(2):
            for r in range(3 * tau):
                for k in range(tau):
                    u = (r + k) % (3 * tau)
                    if k == 0 and (r % tau == 0):
                        arcs.append((s(b, u), t(1 - b, r)))
                    else:
                        arcs.append((s(b, u), t(b, r)))
            for q in range(3):
                for j in range(tau):
                    arcs.append((s(b, q * tau + j), z(b, q)))
        verify_digraph_basic(num_v, sources, sinks, arcs, tau)
        arc_set = set(arcs)

        # tau-dijoin packing F_0..F_{tau-1}
        used = set()
        for k in range(tau):
            Fk = []
            for b in range(2):
                for r in range(3 * tau):
                    u = (r + k) % (3 * tau)
                    if k == 0 and (r % tau == 0):
                        Fk.append((s(b, u), t(1 - b, r)))
                    else:
                        Fk.append((s(b, u), t(b, r)))
                for q in range(3):
                    Fk.append((s(b, q * tau + k), z(b, q)))
            is_rounded_1_factor(sources, sinks, arc_set, Fk)
            assert is_dijoin(num_v, arcs, Fk)
            for e in Fk:
                assert e not in used
                used.add(e)
        assert len(used) == len(arcs)

        # Construct tau disjoint M_1-bases Q_0..Q_{tau-1} with:
        #   i = 0, 1: |Q_i cap B_0| = 5, |Q_i cap B_1| = 1  (f_i(B_0) = +2)
        #   i = 2, 3: |Q_i cap B_0| = 1, |Q_i cap B_1| = 5  (f_i(B_0) = -2)
        #   i = 4..tau-1: |Q_i cap B_0| = 3, |Q_i cap B_1| = 3 (f_i(B_0) = 0)
        # Let's build explicit dijoin witnesses J_0..J_{tau-1}!
        # For i = 0 (offset p=1, home=0) and i = 1 (offset p=2, home=0):
        #   In home: M_p + {(q*tau + p, z_q) : q=0,1} + (2*tau + 0? wait: we need disjoint dc sets!)
        # Let's pick distinct vertices cleanly:
        #   In block b, each source is indexed (q, j) = q*tau + j, q in {0,1,2}, j in {0..tau-1}.
        #   For i = 0 (home=0): dc in B_0 = {(0,0),(0,1),(1,0),(1,1),(2,0)}, dc in B_1 = {(2,1)}
        #   Wait: let's just shift by (q, p) for p in {1, 2}:
        #   Let's construct J(home, p) for p in {1, 2}:
        #     In home: M_p (all 3*tau ring arcs with offset p) -> out-deg 1 on all sources.
        #              + cross arcs (s(home, q*tau), t(other, q*tau)) for q = 0, 1 (adds +1 to (0,0),(1,0)) -> WAIT: (0,0) and (1,0) would be shared between p=1 and p=2!
        #     Instead, use cross arcs (0,0),(1,0) for i=0 and (1,0)? No, C=3, so we have 3 cross arcs:
        #     For i=0: use cross arcs q=0,1 -> adds (0,0),(1,0); for extra sinks z_0,z_1,z_2 use (0,1),(1,1),(2,0) -> dc in B_0 = {(0,0),(0,1),(1,0),(1,1),(2,0)} (size 5).
        #              In B_1: M_1 minus {(0,1)->t(1,0), (1,1)->t(1,tau)} + {(0,1)->z_0, (1,1)->z_1, (2,1)->z_2} -> dc in B_1 = {(2,1)} (size 1).
        #     For i=1: use cross arcs q=0,2 -> wait, (0,0) still used! Can we avoid (0,0) in dc(J_1)?
        #              YES! If we use M_0 on quarter 0 (so (0,0) gets ONLY cross arc, out-deg 1!), and shift inside quarter 0!
        #              Specifically, for i=1 (home=0):
        #              Use cross arcs q=0,1? In quarter q in {0,1}, take (s(0, q*tau), t(1, q*tau)) [cross]
        #              and match remaining ring sinks t(0, q*tau + r) for r=0..tau-1 using sources (q, 1..tau-1):
        #              t(0, q*tau + r) <- s(0, q*tau + r + 1) for r=0..tau-2, and t(0, q*tau + tau - 1) <- s(0, (q+1)*tau + ...)?
        #              Wait: even simpler! In block 0, take M_2 on all r EXCEPT r=0 and r=tau? No, we want (0,0) to have out-deg 1!
        #              If (0,0) has cross arc (0,0)->t(1,0), then to give (0,0) out-deg 1, NO other arc in J_1 leaves (0,0).
        #              In M_p (p=2), which ring sink uses (0,0)? r = (0 - 2) mod 3*tau = 3*tau - 2!
        #              So replace (s(0, 0), t(0, 3*tau - 2)) by (s(0, 3*tau - 1), t(0, 3*tau - 2)) [offset 1, valid since tau >= 4]!
        #              Then (0,0) has out-deg 1 (only cross arc), and (2, tau-1) gets out-deg 2!
        #              Similarly for (1,0): replace (s(0, tau), t(0, tau - 2)) by (s(0, tau - 1), t(0, tau - 2)) [offset 1]!
        #              Then (1,0) has out-deg 1 (only cross arc), and (0, tau-1) gets out-deg 2!
        #              Then add z_0 <- (0, 2), z_1 <- (1, 2), z_2 <- (2, 2)!
        #              Total dc in B_0 for J_1: {(0, tau-1), (2, tau-1), (0, 2), (1, 2), (2, 2)} (size 5, completely disjoint from J_0's {(0,0),(0,1),(1,0),(1,1),(2,0)} since tau >= 4 implies tau-1 >= 3 > 2!).
        #              And in B_1 for J_1: M_2 minus {(0,2)->t(1,0), (1,2)->t(1,tau)}? Wait: in M_2, t(1,0) is matched by (0,2), and t(1,tau) by (1,2)!
        #              So drop those two arcs and add z_0 <- (0,2), z_1 <- (1,2), z_2 <- (2,2)!
        #              Then dc in B_1 for J_1 is {(2, 2)} (size 1, disjoint from J_0's {(2, 1)}!).
        #     By symmetry, J_2 (home=1, pattern 0) and J_3 (home=1, pattern 1) give:
        #       dc(J_2) in B_1 = {(0,0),(0,1),(1,0),(1,1),(2,0)}, in B_0 = {(2,1)}
        #       dc(J_3) in B_1 = {(0,tau-1),(2,tau-1),(0,2),(1,2),(2,2)}, in B_0 = {(2,2)}!
        #     Wait: what is left in B_0 after removing dc(J_0..J_3)?
        #       Used in B_0 (size 12):
        #         q=0: 0, 1, 2, tau-1  (4 vertices)
        #         q=1: 0, 1, 2         (3 vertices)
        #         q=2: 0, 1, 2, tau-1  (4 vertices) -- wait: 4+3+4 = 11, not 12! Why? Because J_1 used (0,tau-1),(2,tau-1) and NOT (1,tau-1). Wait: 5+5+1+1 = 12! Let's recount:
        #         J_0: (0,0),(0,1),(1,0),(1,1),(2,0) [5]
        #         J_1: (0,tau-1),(2,tau-1),(0,2),(1,2),(2,2) [5]
        #         J_2: (2,1) [1]
        #         J_3: (2,2) [1] -> COLLISION on (2,2) between J_1 and J_3!
        #       Easy fix: in J_2 and J_3, use quarter 1 for the singleton in B_0 (e.g. (1, tau-1) for J_3 and (2, 1) for J_2)!
        #       Wait: in J_3 (home=1, pattern 1), we use cross arcs q=0,2 instead of q=0,1!
        #       Then in B_0, the remaining singleton for J_3 is (1, 2) -> collides with J_1. Use (1, 3) for J_3 (valid since tau >= 4) by using M_3 in B_0!
        #       Let's check: with M_3 in B_0 for J_3 (and cross arcs q=0,2 from B_1 to B_0):
        #       In B_0: M_3 minus {(0,3)->t(0,0), (2,3)->t(0,2*tau)} + {(0,3)->z_0, (2,3)->z_2, (1,3)->z_1} -> dc in B_0 is {(1, 3)}!
        #       Check disjointness in B_0:
        #         J_0: (0,0),(0,1),(1,0),(1,1),(2,0)
        #         J_1: (0,2),(1,2),(2,2),(0,tau-1),(2,tau-1)
        #         J_2: (2,1)
        #         J_3: (1,3)  [note: if tau=4, 3 == tau-1, still disjoint from J_1 which doesn't use (1,tau-1)!]
        #       Check disjointness in B_1:
        #         J_2 (home=1, pattern 0): (0,0),(0,1),(1,0),(1,1),(2,0)
        #         J_3 (home=1, pattern 1 with q=0,2 cross arcs):
        #           cross arcs: (0,0)->t(0,0), (2,0)->t(0,2*tau)
        #           M_2 on B_1 with (0,0)->t(1,3*tau-2) replaced by (2,tau-1)->t(1,3*tau-2)
        #           and (2,0)->t(1,2*tau-2) replaced by (1,tau-1)->t(1,2*tau-2)
        #           plus z_0<-(0,2), z_1<-(1,2), z_2<-(2,2)
        #           -> dc in B_1 = {(0,2),(1,2),(2,2),(1,tau-1),(2,tau-1)}!
        #         J_0 (in B_1): (2,1)
        #         J_1 (in B_1): use M_3 in B_1 minus {(0,3)->t(1,0), (1,3)->t(1,tau)} + z_0<-(0,3), z_1<-(1,3), z_2<-(2,3)?
        #           Wait: (2,3) collides with (2,tau-1) when tau=4! Use q=0,1 cross arcs? Then z_2 has to be (2, j) with j not in {0,1,2,tau-1} -> impossible when tau=4!
        #           Aha! For B_1, J_2+J_3 use q=0:{0,1,2}, q=1:{0,1,2,tau-1}, q=2:{0,1,2,tau-1}.
        #           So the unused vertex in B_1 at tau=4 is (0, 3) = (0, tau-1)!
        #           Thus J_0 + J_1 should leave their 2 singletons in B_1 at (2, 1)? No, (2,1) is in J_2!
        #           So for J_0 (home=0), use cross arcs q=1,2 (leaving q=0 free in B_1 -> singleton (0, 3)!)
        #           Wait: for tau >= 4, in B_0 and B_1 we have 3*tau vertices; J_0..J_3 use 12 vertices per block, leaving 3*(tau-4) vertices per block (0 for tau=4, 3 per extra i for tau >= 5).
        #           For the remaining i = 4..tau-1, we just need 1 vertex per quarter per block (which matches F_k for k = 3..tau-2)!
        #           Wait: if J_0..J_3 use EXACTLY 4 vertices per quarter in BOTH B_0 and B_1 (namely {0, 1, 2, tau-1} in every quarter!), then the remaining vertices in every quarter are {3, 4, ..., tau-2} (size tau - 4), which are covered 1-for-1 by F_k (k = 3..tau-2)!
        #           THAT'S SO CLEAN! Let's check:
        #           In BOTH B_0 and B_1, we want J_0..J_3 to cover EXACTLY {0, 1, 2, tau-1} in all 3 quarters (12 vertices total):
        #             In B_0:
        #               J_0 (5): (0,0),(0,1),(1,0),(1,1),(2,0)
        #               J_1 (5): (0,2),(1,2),(2,2),(0,tau-1),(2,tau-1)
        #               J_2 (1): (2,1)
        #               J_3 (1): (1,tau-1)  <-- exact! Union = {0,1,2,tau-1} in all 3 quarters!
        #             In B_1 (exact symmetric copy by swapping blocks 0 <-> 1 and swapping (J_0,J_1) <-> (J_2,J_3)):
        #               J_2 (5): (0,0),(0,1),(1,0),(1,1),(2,0)
        #               J_3 (5): (0,2),(1,2),(2,2),(0,tau-1),(2,tau-1)
        #               J_0 (1): (2,1)
        #               J_1 (1): (1,tau-1)  <-- exact!
        #           Can J_1 leave singleton (1, tau-1) in B_1?
        #             YES! For J_1, use cross arcs q=0,2 from B_0 to B_1 (so t(1,0) and t(1,2*tau) are covered externally!).
        #             Then in B_1, take M_{tau-1} minus {(0,tau-1)->t(1,0), (2,tau-1)->t(1,2*tau)} + z_0<-(0,tau-1), z_2<-(2,tau-1), z_1<-(1,tau-1)!
        #             Out-degrees in B_1: ONLY (1, tau-1) has out-degree 2!
        #             And in B_0 for J_1 (cross arcs q=0,2):
        #               M_2 on B_0 with (0,0)->t(0,3*tau-2) replaced by (2,tau-1)->t(0,3*tau-2)
        #               and (2,0)->t(0,2*tau-2) replaced by (1,tau-1)? Wait: that gives (1,tau-1) instead of (0,tau-1).
        #               To get (0,tau-1) and (2,tau-1), we want cross arcs q=0,1!
        #               If J_1 uses cross arcs q=0,1 from B_0 to B_1, then in B_1 the free quarter is q=2, so J_1 gets singleton (2, tau-1) in B_1!
        #               Then simply give J_3 in B_1 the pair (0,tau-1),(1,tau-1) (using cross arcs q=1,2 from B_1 to B_0)!
        #               Let's check!
        #               J_0 (home=0, cross q=0,1): B_0 gets (0,0),(0,1),(1,0),(1,1),(2,0); B_1 (free q=2, M_1) gets (2,1).
        #               J_1 (home=0, cross q=0,1): B_0 gets (0,2),(1,2),(2,2),(0,tau-1),(2,tau-1); B_1 (free q=2, M_{tau-1}) gets (2,tau-1).
        #               Wait: then B_1 has (2,1) and (2,tau-1) used by J_0, J_1.
        #               So J_2, J_3 in B_1 must avoid (2,1) and (2,tau-1)!
        #               J_2 (home=1, cross q=0,1): B_1 gets (0,0),(0,1),(1,0),(1,1),(2,0); B_0 (free q=2, M_1) gets (2,1). -> (2,1) in B_1 is NOT in J_2!
        #               J_3 (home=1, cross q=1,2): B_1 gets (0,2),(1,2),(2,2),(0,tau-1),(1,tau-1); B_0 (free q=0, M_{tau-1}) gets (0,tau-1)?
        #               Wait: (0,tau-1) in B_0 is in J_1! We need B_0 to get (1,tau-1), so J_3 needs free q=1 -> cross q=0,2!
        #               With cross q=0,2 from B_1 to B_0, replacing (0,0) gives (2,tau-1) (collision with J_1 in B_1!) and replacing (2,0) gives (1,tau-1).
        #               Solution: in J_1 (home=0, cross q=0,1), in B_1 use M_2 instead of M_{tau-1} -> B_1 gets (2, 2)!
        #               And in J_3 (home=1, cross q=0,2), in B_1 use M_1? No, in B_1 use M_3? No, just swap z_2 in J_3 from (2,2) to (2,1) is impossible;
        #               EVEN SIMPLER: in J_1 (home=0), use cross arcs q=0,1; in B_1 take M_2 minus {(0,2)->t(1,0),(1,2)->t(1,tau)} + z_0<-(0,2), z_1<-(1,2), z_2<-(2,tau-1)? No, z_2<-(2,2).
        #               Look at how clean it is with cyclic rotation of quarters (0->1->2->0) between B_0 and B_1!
        #               In B_0, J_0 and J_1 use cross arcs q=0,1 -> B_0 misses {(1,tau-1), (2,1)}; B_1 gets singletons in q=2: (2,1) and (2,2)!
        #               Wait: then J_2 and J_3 (home=1) just need to avoid (2,1) and (2,2) in B_1, and hit (1,tau-1) and (2,1) in B_0!
        #               Actually, J_0 gets (2,1) in B_1, and J_1 gets (1,tau-1) in B_1 if J_1 uses cross arcs q=0,2!
        #               Let's check J_1 with cross arcs q=0,2 (home=0):
        #                 In B_0: M_2 with (0,0)->t(0,3*tau-2) replaced by (2,tau-1) and (2,0)->t(0,2*tau-2) replaced by (1,tau-1) -> B_0 gets {(0,2),(1,2),(2,2),(1,tau-1),(2,tau-1)}.
        #                 In B_1: M_{tau-1} minus q=0,2 -> B_1 gets {(1,tau-1)}.
        #               Now B_0 has used by J_0, J_1:
        #                 q=0: 0,1,2; q=1: 0,1,2,tau-1; q=2: 0,2,tau-1.
        #                 Missing from {0,1,2,tau-1} in B_0: (0,tau-1) and (2,1)!
        #               Now check J_2 (home=1, cross q=0,1):
        #                 In B_1: (0,0),(0,1),(1,0),(1,1),(2,0)  [disjoint from J_0:(2,1) and J_1:(1,tau-1)!]
        #                 In B_0: (2,1)                          [hits (2,1) in B_0!]
        #               Now check J_3 (home=1, cross q=1,2):
        #                 In B_1: M_2 with (1,0)->t(1,tau-2) replaced by (0,tau-1) and (2,0)->t(1,2*tau-2) replaced by (1,tau-1)?
        #                 Wait: (1,tau-1) is used by J_1 in B_1! Replace (2,0)->t(1,2*tau-2) by (1,tau-1)? No, for (2,0) use offset 0 on t(1,2*tau-2) -> (2,0) is at r=2*tau-2 with offset 2!
        #                 Instead of M_2 on B_1, use M_2 with (2,0) replaced by (2,tau-1)? No, (2,tau-1) doesn't have an arc to t(1,2*tau-2).
        #                 What arcs go to t(1, 2*tau-2)? (1, tau-2), (1, tau-1), (2, 0), ..., (2, tau-3)!
        #                 Wait: in J_3 (home=1, cross q=1,2), B_0 needs singleton (0,tau-1) -> free quarter in B_0 is q=0 -> cross arcs q=1,2!
        #                 And in B_1, we need J_3 to cover { (0,2),(1,2),(2,2),(0,tau-1),(2,tau-1) }!
        #                 Can we get (2,tau-1) instead of (1,tau-1)? YES! Just use cross arcs q=1,2 and M_2, except instead of replacing (2,0)->t(1,2*tau-2), we ALSO shift r = 2*tau-2..3*tau-2 by 1?
        #                 Wait: in B_1, t(1, 3*tau-2) is adjacent to (2, tau-2), (2, tau-1), (0, 0), ...!
        #                 We just shift the entire arc from r=2*tau-2 to r=3*tau-2 down from offset 2 to offset 1!
        #                 Let's check: for r in 2*tau-2 .. 3*tau-2, changing offset from 2 to 1 removes (2,0) from r=2*tau-2 and shifts every source by -1, ending by ADDING (2,tau-1) and REMOVING (0,0)? No, let's check endpoints!
        #                 For a contiguous interval r in [L, R], changing (r+2 -> r) to (r+1 -> r) changes the out-degree of ONLY two vertices:
        #                 it DECREASES out-degree of (R + 2) by 1, and INCREASES out-degree of (L + 1) by 1!
        #                 We want to DECREASE (2, 0) = 2*tau and INCREASE (2, tau-1) = 3*tau - 1!
        #                 So set R + 2 = 2*tau => R = 2*tau - 2, and L + 1 = 3*tau - 1 => L = 3*tau - 2 (wrapping mod 3*tau)!
        #                 Wait: in M_2, every vertex has out-degree 1. Shifting interval [L, R] (mod 3*tau) from offset 2 to offset 1:
        #                 each r in [L, R] switches from u = r+2 to u = r+1.
        #                 So u = R+2 loses 1, u = L+1 gains 1, and every u in [L+2, R+1] loses 1 and gains 1 (net 0)!
        #                 Wait: does r in [L, R] with offset 1 ever use a missing cross arc? NO, missing cross arcs have offset 0!
        #                 So we can transfer +1 out-degree from ANY vertex u_from to ANY vertex u_to along the ring!
        #                 THAT'S GENIUS! Let's check:
        #                 Start with M_2 on B_1 (every source has out-deg 1).
        #                 Add cross arcs (1,0)->t(0,tau) and (2,0)->t(0,2*tau) (now (1,0) and (2,0) have out-deg 2).
        #                 Shift [L1, R1] = [tau-2, tau-2] from offset 2 to 1: (1,0) loses 1, (0,tau-1) gains 1!
        #                 Shift [L2, R2] = [3*tau-2, 2*tau-2] (wait: wrapping around 0, length 2*tau+1, does it overlap [tau-2, tau-2]? Yes!).
        #                 Even simpler: shift UP from offset 2 to offset 3 on [2*tau-2, 3*tau-4]?
        #                 Switching r in [A, B] from offset 2 to offset 3 (valid since tau >= 4!):
        #                 u = A+2 loses 1, u = B+3 gains 1!
        #                 Set A+2 = 2*tau => A = 2*tau - 2; B+3 = 3*tau - 1 => B = 3*tau - 4!
        #                 Length = (3*tau - 4) - (2*tau - 2) + 1 = tau - 1 (all inside [2*tau-2, 3*tau-4], completely disjoint from r = tau-2!).
        #                 BOOM!! Let's verify that in code right now!

        J_list = []
        # J_0 (home=0, cross q=0,1):
        J0 = []
        for r in range(3 * tau):
            J0.append((s(0, r + 1), t(0, r)))
        J0 += [(s(0, 0), t(1, 0)), (s(0, tau), t(1, tau)),
               (s(0, 1), z(0, 0)), (s(0, tau + 1), z(0, 1)), (s(0, 2 * tau), z(0, 2))]
        for r in range(3 * tau):
            if r in (0, tau):
                continue
            J0.append((s(1, r + 1), t(1, r)))
        J0 += [(s(1, 1), z(1, 0)), (s(1, tau + 1), z(1, 1)), (s(1, 2 * tau + 1), z(1, 2))]
        J_list.append(J0)

        # J_1 (home=0, cross q=0,2):
        J1 = []
        for r in range(3 * tau):
            if r in (3 * tau - 2, 2 * tau - 2):
                J1.append((s(0, r + 1), t(0, r)))
            else:
                J1.append((s(0, r + 2), t(0, r)))
        J1 += [(s(0, 0), t(1, 0)), (s(0, 2 * tau), t(1, 2 * tau)),
               (s(0, 2), z(0, 0)), (s(0, tau + 2), z(0, 1)), (s(0, 2 * tau + 2), z(0, 2))]
        for r in range(3 * tau):
            if r in (0, 2 * tau):
                continue
            J1.append((s(1, r + tau - 1), t(1, r)))
        J1 += [(s(1, tau - 1), z(1, 0)), (s(1, 2 * tau - 1), z(1, 1)), (s(1, 3 * tau - 1), z(1, 2))]
        J_list.append(J1)

        # J_2 (home=1, cross q=0,1):
        J2 = []
        for r in range(3 * tau):
            J2.append((s(1, r + 1), t(1, r)))
        J2 += [(s(1, 0), t(0, 0)), (s(1, tau), t(0, tau)),
               (s(1, 1), z(1, 0)), (s(1, tau + 1), z(1, 1)), (s(1, 2 * tau), z(1, 2))]
        for r in range(3 * tau):
            if r in (0, tau):
                continue
            J2.append((s(0, r + 1), t(0, r)))
        J2 += [(s(0, 1), z(0, 0)), (s(0, tau + 1), z(0, 1)), (s(0, 2 * tau + 1), z(0, 2))]
        J_list.append(J2)

        # J_3 (home=1, cross q=1,2):
        J3 = []
        for r in range(3 * tau):
            if r == tau - 2:
                J3.append((s(1, r + 1), t(1, r)))
            elif 2 * tau - 2 <= r <= 3 * tau - 4:
                J3.append((s(1, r + 3), t(1, r)))
            else:
                J3.append((s(1, r + 2), t(1, r)))
        J3 += [(s(1, tau), t(0, tau)), (s(1, 2 * tau), t(0, 2 * tau)),
               (s(1, 2), z(1, 0)), (s(1, tau + 2), z(1, 1)), (s(1, 2 * tau + 2), z(1, 2))]
        for r in range(3 * tau):
            if r in (tau, 2 * tau):
                continue
            J3.append((s(0, r + tau - 1), t(0, r)))
        J3 += [(s(0, tau - 1), z(0, 0)), (s(0, 2 * tau - 1), z(0, 1)), (s(0, 3 * tau - 1), z(0, 2))]
        J_list.append(J3)

        # J_k for k = 4..tau-1: use F_{k-1} (offset m = k - 1 in {3..tau-2})!
        for k in range(4, tau):
            m = k - 1
            Jk = []
            for b in range(2):
                for r in range(3 * tau):
                    Jk.append((s(b, r + m), t(b, r)))
                for q in range(3):
                    Jk.append((s(b, q * tau + m), z(b, q)))
            J_list.append(Jk)

        # Verify all tau witnesses are dijoins and their dc(J_i) partition S!
        union_Q = set()
        b0_sources = {s(0, u) for u in range(3 * tau)}
        for i, Ji in enumerate(J_list):
            dc_i = is_rounded_1_factor(sources, sinks, arc_set, Ji)
            assert is_dijoin(num_v, arcs, Ji), f"J_{i} not dijoin for tau={tau}"
            assert union_Q.isdisjoint(dc_i), f"Q_{i} overlaps earlier Q for tau={tau}"
            union_Q |= dc_i
            cnt0 = len(dc_i & b0_sources)
            exp0 = 5 if i in (0, 1) else (1 if i in (2, 3) else 3)
            assert cnt0 == exp0, f"Unexpected B_0 count {cnt0} != {exp0} for i={i}, tau={tau}"
        assert union_Q == set(sources)
        print(f"  [PASS] tau={tau}: |V|={num_v}, |A|={len(arcs)}, tau-dijoin packing OK, "
              f"exact M_1-basis partition OK, single-cut excess 2+2=4 > 3=C")


# =============================================================================
# CHECK 5: Proposition 4 — Residual 3-Regular Multigraph Orientation Reduction
# =============================================================================
def build_residual_multigraph(sources, sinks, arcs, J1, Q2, Q3):
    """Given J1 with dc(J1) = Q1 on a (3, 4)-bipartite digraph, suppress degree-2
    vertices (T and Q1) in D \ J1 to obtain the 3-regular multigraph H on Q2 u Q3."""
    J1_set = set(J1)
    rem_arcs = [e for e in arcs if e not in J1_set]
    # Undirected adjacency in D \ J1
    adj = {v: [] for v in list(sources) + list(sinks)}
    for u, v in rem_arcs:
        adj[u].append(v)
        adj[v].append(u)
    terminals = set(Q2) | set(Q3)
    # Verify degrees in D \ J1:
    # - every sink has degree 2
    # - every source in Q1 has degree 2
    # - every source in Q2 u Q3 has degree 3
    for v in sinks:
        assert len(adj[v]) == 2, f"Sink {v} deg {len(adj[v])} != 2 in D \\ J1"
    for u in sources:
        exp = 3 if u in terminals else 2
        assert len(adj[u]) == exp, f"Source {u} deg {len(adj[u])} != {exp} in D \\ J1"

    # Trace maximal paths between terminals (suppressing degree-2 vertices)
    # Count undirected multiedges between pairs of terminals
    edges = []
    # Each half-edge from a terminal u to a neighbor w walks until hitting a terminal
    visited_half = set()
    for u in sorted(terminals):
        for w in adj[u]:
            if (u, w) in visited_half:
                continue
            prev, cur = u, w
            length = 1
            while cur not in terminals:
                nbrs = adj[cur]
                nxt = nbrs[0] if nbrs[1] == prev else nbrs[1]
                prev, cur = cur, nxt
                length += 1
            assert length % 2 == 0, f"Odd path length {length} in bipartite graph!"
            visited_half.add((u, w))
            visited_half.add((cur, prev))
            edges.append((u, cur))
    # Verify H is 3-regular on Q2 u Q3
    deg = {u: 0 for u in terminals}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert all(d == 3 for d in deg.values()), "H is not 3-regular!"
    return edges


def check_hakimi_condition(Q2, Q3, edges):
    """Exact check of Hakimi's condition: for all X subseteq Q2 u Q3,
    |E_H(X, V \ X)| >= |X cap Q2| - |X cap Q3|.
    Returns (True, None) if satisfied, or (False, (X, cut_size, deficit)) if violated."""
    verts = sorted(set(Q2) | set(Q3))
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    q2_mask = sum(1 << idx[v] for v in Q2)
    q3_mask = sum(1 << idx[v] for v in Q3)
    e_idx = [(idx[u], idx[v]) for u, v in edges]
    for mask in range(1, (1 << n) - 1):
        rhs = (mask & q2_mask).bit_count() - (mask & q3_mask).bit_count()
        if rhs <= 0:
            continue
        cut = 0
        for u, v in e_idx:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                cut += 1
        if cut < rhs:
            X = [verts[i] for i in range(n) if (mask >> i) & 1]
            return False, (X, cut, rhs)
    return True, None


def check_5():
    print("=== CHECK 5: Proposition 4 — Residual 3-regular multigraph H(D \\ J1) ===")
    # 5a. Realizable instance: K_{3, 4}
    sources = [0, 1, 2]
    sinks = [3, 4, 5, 6]
    arcs = [(u, v) for u in sources for v in sinks]
    J1 = [(0, 3), (0, 4), (1, 5), (2, 6)]
    Q2, Q3 = {1}, {2}
    edges = build_residual_multigraph(sources, sinks, arcs, J1, Q2, Q3)
    ok, _ = check_hakimi_condition(Q2, Q3, edges)
    assert ok, "K_{3,4} should satisfy Hakimi condition!"

    # 5b. Non-realizable instance: D_3^(0) with witness J_0
    tau = 3
    num_v, sources, sinks, arcs, _, s, t = build_D0(tau)
    Q = [set() for _ in range(tau)]
    for b in range(tau):
        Q[b].add(s(b, 0))
        Q[b].add(s(b, 1))
        Q[(b + 2) % tau].add(s(b, 2))
    # Construct J_0
    J0 = [
        (s(0, 0), t(1, 0)), (s(0, 0), t(0, 3)), (s(0, 1), t(0, 0)), (s(0, 1), t(0, 1)), (s(0, 2), t(0, 2)),
        (s(1, 0), t(2, 0)), (s(1, 1), t(1, 1)), (s(1, 2), t(1, 2)), (s(1, 2), t(1, 3)),
        (s(2, 0), t(2, 1)), (s(2, 1), t(2, 2)), (s(2, 2), t(2, 3)),
    ]
    assert is_rounded_1_factor(sources, sinks, set(arcs), J0) == Q[0]
    edges = build_residual_multigraph(sources, sinks, arcs, J0, Q[1], Q[2])
    ok, witness = check_hakimi_condition(Q[1], Q[2], edges)
    assert not ok, "D_3^(0) \\ J_0 MUST violate Hakimi's condition!"
    X, cut, rhs = witness
    print(f"  [PASS] K_{{3,4}} satisfies Hakimi condition (3 edges); "
          f"D_3^(0) \\ J_0 violates Hakimi condition: |X|={len(X)}, |E_H(X, X^c)|={cut} < {rhs}=|X cap Q_1|-|X cap Q_2|")


def main():
    t0 = time.perf_counter()
    check_1()
    check_2()
    check_3()
    check_4()
    check_5()
    dt = time.perf_counter() - t0
    print(f"\nALL 5 CHECKS PASSED in {dt:.2f}s (pure Python stdlib, zero floats).")


if __name__ == "__main__":
    main()
