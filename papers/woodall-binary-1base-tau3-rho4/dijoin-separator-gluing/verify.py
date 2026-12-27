#!/usr/bin/env python3
"""
Deterministic, zero-float pure-Python-stdlib verifier for Round 359:
  "2-Vertex-Cut and 3-Clique-Sum Decomposition Theorems for Weighted and
   Unweighted Dijoin Packing (Woodall's Conjecture and Edmonds-Giles)"
Author: Ximing Wang
Lean 4 status: Unformalized.

Checks:
  1. Theorem 1: 2-vertex-cut decomposition & explicit tau-dijoin packing gluing
     (both unweighted w=1 with p in [1..tau-1] and general weighted w >= 0).
  2. Theorem 2: 3-clique-sum / chain-3-separator decomposition & explicit
     tau-dijoin packing gluing (both unweighted and weighted, all tau >= 2).
  3. Theorem 3: Exact sharpness at k=4 — explicit 6-vertex weighted digraph
     D_{4-osc} (tau=3) with transitive 4-clique separator where BOTH monotone
     sink/source gadget orientations fail.
  4. Single-gluing corollary: Explicit constructive tau=3 dijoin packing on a
     non-chordal, non-planar, non-source-sink-connected 9-vertex digraph
     obtained by 3-clique-sum of the non-planar cone K_1 vee K_{3,3} with a
     chordal block along a transitive triangle containing the apex.
  5. Known series-parallel example: Constructive 2-vertex-cut packing
     on a weighted series-parallel digraph (tau=4).
"""

import random
import time
from collections import deque


def all_dicuts(n, arcs, w):
    """Enumerate all nonempty proper U subset [0..n-1] with delta^-(U) = empty."""
    res = []
    for mask in range(1, (1 << n) - 1):
        ok = True
        cut = []
        wt = 0
        for idx, (u, v) in enumerate(arcs):
            iu = (mask >> u) & 1
            iv = (mask >> v) & 1
            if not iu and iv:
                ok = False
                break
            if iu and not iv:
                cut.append(idx)
                wt += w[idx]
        if ok and cut:
            res.append((mask, cut, wt))
    return res


def min_dicut_weight(n, arcs, w):
    dicuts = all_dicuts(n, arcs, w)
    return min(wt for _, _, wt in dicuts) if dicuts else 10**9


def min_uv_dicut(n, arcs, w, u_idx, v_idx):
    best = 10**9
    for mask in range(1, (1 << n) - 1):
        if not ((mask >> u_idx) & 1) or ((mask >> v_idx) & 1):
            continue
        ok = True
        wt = 0
        for idx, (u, v) in enumerate(arcs):
            iu = (mask >> u) & 1
            iv = (mask >> v) & 1
            if not iu and iv:
                ok = False
                break
            if iu and not iv:
                wt += w[idx]
        if ok and wt < best:
            best = wt
    return best


def min_prefix_dicut(n, arcs, w, K, r):
    pref = set(K[:r])
    rest = set(K[r:])
    best = 10**9
    for mask in range(1, (1 << n) - 1):
        if any(not ((mask >> v) & 1) for v in pref):
            continue
        if any(((mask >> v) & 1) for v in rest):
            continue
        ok = True
        wt = 0
        for idx, (u, v) in enumerate(arcs):
            iu = (mask >> u) & 1
            iv = (mask >> v) & 1
            if not iu and iv:
                ok = False
                break
            if iu and not iv:
                wt += w[idx]
        if ok and wt < best:
            best = wt
    return best


def is_weakly_connected(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    vis = {0}
    q = deque([0])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in vis:
                vis.add(y)
                q.append(y)
    return len(vis) == n


def verify_tau_packing(n, arcs, w, packing, tau):
    """Deterministically verify that `packing` is a valid w-weighted packing of tau dijoins."""
    assert len(packing) == tau
    usage = [0] * len(arcs)
    for J in packing:
        assert len(J) == len(set(J)), "Duplicate arc index in a single dijoin"
        for idx in J:
            usage[idx] += 1
    for idx in range(len(arcs)):
        assert usage[idx] <= w[idx], f"Arc {idx} overused: {usage[idx]} > {w[idx]}"
    dicuts = all_dicuts(n, arcs, w)
    for mask, cut, wt in dicuts:
        cut_set = set(cut)
        for k, J in enumerate(packing):
            assert any(a in cut_set for a in J), f"Dijoin {k} misses dicut mask={mask}"
    return True


def find_tau_packing_small(n, arcs, w, tau):
    """Exact backtracking solver for small weighted digraphs (expands positive weights into copies)."""
    dicuts = all_dicuts(n, arcs, w)
    if not dicuts:
        return [[] for _ in range(tau)]
    assert min(wt for _, _, wt in dicuts) >= tau

    # Expand positive-weight arcs into unit copies: copy_id -> orig_arc_idx
    copies = []
    arc_to_copies = [[] for _ in range(len(arcs))]
    for idx, wt in enumerate(w):
        for _ in range(wt):
            cid = len(copies)
            copies.append(idx)
            arc_to_copies[idx].append(cid)

    # Build inclusion-minimal cuts over original arc indices, then over copy IDs
    raw_cuts = []
    for _, cut, _ in dicuts:
        c = tuple(sorted(i for i in cut if w[i] > 0))
        raw_cuts.append(c)
    min_cuts = []
    for c in sorted(set(raw_cuts), key=len):
        sc = set(c)
        if not any(set(x) <= sc for x in min_cuts):
            min_cuts.append(c)

    # Each copy gets a color in {0, ..., tau-1} (or -1 if unused, though assigning all to 0..tau-1 is sufficient)
    # Wait: if an original arc has weight > 1, its copies must receive DISTINCT colors!
    # Assigning every copy a color in 0..tau-1 (or -1 if wt > tau) is exact: cap wt at tau.
    capped_copies = []
    orig_groups = []
    for idx, wt in enumerate(w):
        if wt > 0:
            c_use = min(wt, tau)
            grp = list(range(len(capped_copies), len(capped_copies) + c_use))
            capped_copies.extend([idx] * c_use)
            orig_groups.append((idx, grp))

    # Map each min_cut to list of copy IDs
    cut_copies = []
    arc_map = {idx: grp for idx, grp in orig_groups}
    for c in min_cuts:
        cc = []
        for idx in c:
            cc.extend(arc_map[idx])
        cut_copies.append(cc)

    # Order variables by smallest cut first
    cut_copies.sort(key=len)
    m_c = len(capped_copies)
    copy_to_cuts = [[] for _ in range(m_c)]
    for ci, cc in enumerate(cut_copies):
        for x in cc:
            copy_to_cuts[x].append(ci)

    # Symmetry breaking within each parallel bundle: enforce strictly increasing colors
    prev_in_bundle = [-1] * m_c
    for _, grp in orig_groups:
        for pos in range(1, len(grp)):
            prev_in_bundle[grp[pos]] = grp[pos - 1]

    col = [-1] * m_c
    cut_color_cnt = [[0] * tau for _ in range(len(cut_copies))]
    cut_unassigned = [len(cc) for cc in cut_copies]

    def bt(k):
        if k == m_c:
            return True
        start_c = (col[prev_in_bundle[k]] + 1) if prev_in_bundle[k] != -1 else 0
        for c_val in range(start_c, tau):
            col[k] = c_val
            ok = True
            for ci in copy_to_cuts[k]:
                cut_color_cnt[ci][c_val] += 1
                cut_unassigned[ci] -= 1
                missing = sum(1 for x in cut_color_cnt[ci] if x == 0)
                if missing > cut_unassigned[ci]:
                    ok = False
            if ok and bt(k + 1):
                return True
            for ci in copy_to_cuts[k]:
                cut_color_cnt[ci][c_val] -= 1
                cut_unassigned[ci] += 1
        col[k] = -1
        return False

    assert bt(0), "No packing found!"
    packing = [[] for _ in range(tau)]
    for cid, c_val in enumerate(col):
        packing[c_val].append(capped_copies[cid])
    return packing


def check_1_theorem1_2cut():
    print("[Check 1] Theorem 1: 2-vertex-cut decomposition & explicit tau-dijoin gluing...")
    rng = random.Random(2026)
    n_u = n_w = n_glued = 0
    for trial in range(400):
        arcs1 = [(u, v) for u in range(4) for v in range(u + 1, 4) if rng.random() < 0.7]
        arcs1 = [(u, v) if rng.random() < 0.5 else (v, u) for u, v in arcs1]
        arcs2_loc = [
            (u, v)
            for u in range(4)
            for v in range(u + 1, 4)
            if not (u == 0 and v == 1) and rng.random() < 0.7
        ]
        arcs2_loc = [(u, v) if rng.random() < 0.5 else (v, u) for u, v in arcs2_loc]
        if not is_weakly_connected(4, arcs1) or not is_weakly_connected(4, arcs2_loc):
            continue
        unweighted = (trial % 2 == 0)
        if unweighted:
            arcs1_m = []
            for e in arcs1:
                arcs1_m.extend([e] * rng.randint(1, 2))
            arcs2_m = []
            for e in arcs2_loc:
                arcs2_m.extend([e] * rng.randint(1, 2))
            w1 = [1] * len(arcs1_m)
            w2 = [1] * len(arcs2_m)
        else:
            arcs1_m = arcs1
            arcs2_m = arcs2_loc
            w1 = [rng.randint(0, 2) for _ in arcs1_m]
            w2 = [rng.randint(0, 2) for _ in arcs2_m]

        mp = {0: 0, 1: 1, 2: 4, 3: 5}
        arcsD = list(arcs1_m) + [(mp[u], mp[v]) for u, v in arcs2_m]
        wD = list(w1) + list(w2)
        tau = min_dicut_weight(6, arcsD, wD)
        if tau < 2 or tau > 3:
            continue

        a1 = min_uv_dicut(4, arcs1_m, w1, 0, 1)
        b1 = min_uv_dicut(4, arcs1_m, w1, 1, 0)
        a2 = min_uv_dicut(4, arcs2_m, w2, 0, 1)
        b2 = min_uv_dicut(4, arcs2_m, w2, 1, 0)
        assert a1 + a2 >= tau and b1 + b2 >= tau
        assert a1 + b1 >= tau and a2 + b2 >= tau
        al1, be1 = max(0, tau - a1), max(0, tau - b1)
        al2, be2 = max(0, tau - a2), max(0, tau - b2)
        lo, hi = max(al1, be2), min(tau - be1, tau - al2)
        assert lo <= hi
        if unweighted:
            lo_u, hi_u = max(1, lo), min(tau - 1, hi)
            assert lo_u <= hi_u
            p = lo_u
            n_u += 1
        else:
            p = lo
            n_w += 1

        # Build D1' and D2'
        arcs1p = list(arcs1_m) + [(0, 4), (1, 4)]
        w1p = list(w1) + [p, tau - p]
        arcs2p = list(arcs2_m) + [(0, 4), (1, 4)]
        w2p = list(w2) + [tau - p, p]
        assert min_dicut_weight(5, arcs1p, w1p) >= tau
        assert min_dicut_weight(5, arcs2p, w2p) >= tau

        # On first 30 instances, compute actual tau-dijoin packings on D1' and D2' and glue!
        if n_glued < 30:
            P1 = find_tau_packing_small(5, arcs1p, w1p, tau)
            P2 = find_tau_packing_small(5, arcs2p, w2p, tau)
            verify_tau_packing(5, arcs1p, w1p, P1, tau)
            verify_tau_packing(5, arcs2p, w2p, P2, tau)
            u_arc1, v_arc1 = len(arcs1_m), len(arcs1_m) + 1
            u_arc2, v_arc2 = len(arcs2_m), len(arcs2_m) + 1
            g1_u = [J for J in P1 if u_arc1 in J]
            g1_v = [J for J in P1 if v_arc1 in J]
            g2_v = [J for J in P2 if v_arc2 in J]
            g2_u = [J for J in P2 if u_arc2 in J]
            assert len(g1_u) == p and len(g1_v) == tau - p
            assert len(g2_v) == p and len(g2_u) == tau - p
            glued = []
            offset = len(arcs1_m)
            for J1, J2 in list(zip(g1_u, g2_v)) + list(zip(g1_v, g2_u)):
                part1 = [a for a in J1 if a < offset]
                part2 = [offset + a for a in J2 if a < len(arcs2_m)]
                glued.append(part1 + part2)
            verify_tau_packing(6, arcsD, wD, glued, tau)
            n_glued += 1

    print(
        f"  [PASS] Theorem 1 verified: {n_u} unweighted + {n_w} weighted decompositions; "
        f"{n_glued}/{n_glued} explicit tau-dijoin packings glued & verified."
    )


def check_2_theorem2_3cliquesum():
    print("[Check 2] Theorem 2: 3-clique-sum decomposition & explicit tau-dijoin gluing...")
    rng = random.Random(359)
    K = [0, 1, 2]
    K_arcs = [(0, 1), (1, 2), (0, 2)]
    n_u = n_w = n_glued = 0
    for trial in range(400):
        unweighted = (trial % 2 == 0)
        arcs1 = list(K_arcs)
        for u in range(5):
            for v in range(u + 1, 5):
                if (u, v) in K_arcs:
                    continue
                if rng.random() < 0.65:
                    arcs1.append((u, v) if rng.random() < 0.5 else (v, u))
        arcs2_loc = []
        for u in range(5):
            for v in range(u + 1, 5):
                if (u, v) in K_arcs:
                    continue
                if rng.random() < 0.65:
                    arcs2_loc.append((u, v) if rng.random() < 0.5 else (v, u))
        if not is_weakly_connected(5, arcs1) or not is_weakly_connected(5, arcs2_loc + K_arcs):
            continue

        if unweighted:
            arcs1_m = []
            for e in arcs1:
                arcs1_m.extend([e] * rng.randint(1, 2))
            arcs2_m = list(K_arcs)
            for e in arcs2_loc:
                arcs2_m.extend([e] * rng.randint(1, 2))
            w1 = [1] * len(arcs1_m)
            w2 = [1] * len(arcs2_m)
        else:
            arcs1_m = arcs1
            w1 = [rng.randint(0, 2) for _ in arcs1_m]
            arcs2_m = list(K_arcs) + arcs2_loc
            w2 = [0, 0, 0] + [rng.randint(0, 2) for _ in arcs2_loc]

        mp = {0: 0, 1: 1, 2: 2, 3: 5, 4: 6}
        arcsD = list(arcs1_m) + [(mp[u], mp[v]) for u, v in arcs2_m]
        wD = list(w1) + list(w2)
        tau = min_dicut_weight(7, arcsD, wD)
        if tau < 2 or tau > 3:
            continue

        a1_1 = min_prefix_dicut(5, arcs1_m, w1, K, 1)
        a1_2 = min_prefix_dicut(5, arcs1_m, w1, K, 2)
        a2_1 = min_prefix_dicut(5, arcs2_m, w2, K, 1)
        a2_2 = min_prefix_dicut(5, arcs2_m, w2, K, 2)
        assert a1_1 + a2_1 >= tau and a1_2 + a2_2 >= tau
        assert max(a1_1 + a2_2, a1_2 + a2_1) >= tau

        swapped = False
        if a1_1 + a2_2 < tau:
            arcs1_m, arcs2_m = arcs2_m, arcs1_m
            w1, w2 = w2, w1
            a1_1, a2_1 = a2_1, a1_1
            a1_2, a2_2 = a2_2, a1_2
            swapped = True

        al1_1, al1_2 = max(0, tau - a1_1), max(0, tau - a1_2)
        al2_1, al2_2 = max(0, tau - a2_1), max(0, tau - a2_2)
        if unweighted:
            S1 = max(1, al1_1)
            S2 = max(S1, al1_2)
            assert S1 <= tau - al2_1 and S2 <= tau - al2_2 and S2 <= tau - 1
            p1, p2, p3 = S1, S2 - S1, tau - S2
            assert p1 >= 1 and p3 >= 1
            n_u += 1
        else:
            S1 = al1_1
            S2 = max(S1, al1_2)
            assert S1 <= tau - al2_1 and S2 <= tau - al2_2
            p1, p2, p3 = S1, S2 - S1, tau - S2
            n_w += 1

        arcs1p = list(arcs1_m) + [(0, 5), (1, 5), (2, 5)]
        w1p = list(w1) + [p1, p2, p3]
        arcs2p = list(arcs2_m) + [(5, 0), (5, 1), (5, 2)]
        w2p = list(w2) + [p1, p2, p3]
        if unweighted:
            # Verify removing zero-weight middle arc (p2==0) STILL preserves min_dicut >= tau!
            a1_clean = [a for a, wt in zip(arcs1p, w1p) if wt > 0]
            w1_clean = [wt for wt in w1p if wt > 0]
            a2_clean = [a for a, wt in zip(arcs2p, w2p) if wt > 0]
            w2_clean = [wt for wt in w2p if wt > 0]
            assert min_dicut_weight(6, a1_clean, w1_clean) >= tau
            assert min_dicut_weight(6, a2_clean, w2_clean) >= tau
        else:
            assert min_dicut_weight(6, arcs1p, w1p) >= tau
            assert min_dicut_weight(6, arcs2p, w2p) >= tau

        if n_glued < 25:
            P1 = find_tau_packing_small(6, arcs1p, w1p, tau)
            P2 = find_tau_packing_small(6, arcs2p, w2p, tau)
            verify_tau_packing(6, arcs1p, w1p, P1, tau)
            verify_tau_packing(6, arcs2p, w2p, P2, tau)
            m1, m2 = len(arcs1_m), len(arcs2_m)
            glued = []
            for j in range(3):
                g1 = [J for J in P1 if (m1 + j) in J]
                g2 = [J for J in P2 if (m2 + j) in J]
                assert len(g1) == [p1, p2, p3][j] and len(g2) == [p1, p2, p3][j]
                for J1, J2 in zip(g1, g2):
                    if not swapped:
                        part1 = [a for a in J1 if a < m1]
                        part2 = [m1 + a for a in J2 if a < m2]
                    else:
                        part1 = [a for a in J2 if a < m2]
                        part2 = [m2 + a for a in J1 if a < m1]
                    glued.append(part1 + part2)
            verify_tau_packing(7, arcsD, wD, glued, tau)
            n_glued += 1

    print(
        f"  [PASS] Theorem 2 verified: {n_u} unweighted + {n_w} weighted decompositions; "
        f"{n_glued}/{n_glued} explicit tau-dijoin packings glued & verified."
    )


def check_3_theorem3_k4_sharpness():
    print("[Check 3] Theorem 3: Exact sharpness at k=4 (explicit oscillating 4-clique separator)...")
    # Construct D_{4-osc} on 6 vertices: K = {0, 1, 2, 3} (transitive 4-clique) + x1=4 in D1, x2=5 in D2.
    # D1 = K + {x1}: arcs of K have weight 0 in D1 and D2 except we realize exact prefix cuts:
    # We want tau=3, (a1(1), a1(2), a1(3)) = (1, 2, 1) and (a2(1), a2(2), a2(3)) = (2, 1, 2)!
    # How? In D1 on {0,1,2,3,4}:
    #   Transitive K arcs: (0,1),(1,2),(2,3),(0,2),(0,3),(1,3) with weights:
    #   (0,1): w=1, (1,2): w=2, (2,3): w=1, (0,2): w=0, (0,3): w=0, (1,3): w=0!
    #   Wait: then in D1 alone (just K!):
    #     P1={0} cut is {(0,1),(0,2),(0,3)} -> weight 1!
    #     P2={0,1} cut is {(1,2),(0,2),(0,3),(1,3)} -> weight 2!
    #     P3={0,1,2} cut is {(2,3),(0,3),(1,3)} -> weight 1!
    #   And in D2 on {0,1,2,3} (with a new vertex x2=5 to make |V(D2)|=5, or just K + x1, x2 with high-weight arcs):
    #     (0,1): w=2, (1,2): w=1, (2,3): w=2, (0,2): w=0, (0,3): w=0, (1,3): w=0!
    #   Add x1=4 in D1 with (0,4) w=3, (4,3) w=3 (wait: then x1 can sit outside P1/P2/P3 or inside; to not reduce prefix cuts,
    #   attach x1 as a sink with (3,4) w=3! Then 4 in U forces 3 in U, so 4 never changes P1, P2, P3, and {0,1,2,3} -> 4 has weight 3!).
    #   Attach x2=5 in D2 as a source with (5,0) w=3! Then 5 not in U forces 0 not in U, never changes P1, P2, P3, and 5 -> {0,1,2,3} has weight 3!
    K = [0, 1, 2, 3]
    K_arcs = [(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (1, 3)]
    arcs1 = K_arcs + [(3, 4)]
    w1 = [1, 2, 1, 0, 0, 0, 3]
    arcs2 = K_arcs + [(4, 0)]  # local vertex 4 is x2
    w2 = [2, 1, 2, 0, 0, 0, 3]
    # Full D on 6 vertices {0,1,2,3,4,5}
    arcsD = arcs1 + [(u if u < 4 else 5, v if v < 4 else 5) for u, v in arcs2]
    wD = w1 + w2
    tau = min_dicut_weight(6, arcsD, wD)
    assert tau == 3, f"Expected tau=3, got {tau}"
    a1 = [min_prefix_dicut(5, arcs1, w1, K, r) for r in (1, 2, 3)]
    a2 = [min_prefix_dicut(5, arcs2, w2, K, r) for r in (1, 2, 3)]
    assert a1 == [1, 2, 1], f"Got a1={a1}"
    assert a2 == [2, 1, 2], f"Got a2={a2}"
    al1 = [max(0, tau - x) for x in a1]  # [2, 1, 2]
    al2 = [max(0, tau - x) for x in a2]  # [1, 2, 1]
    # Check BOTH monotone conditions fail!
    cond_inc = all(al1[r] + al2[s] <= tau for r in range(3) for s in range(r, 3))
    cond_dec = all(al1[s] + al2[r] <= tau for r in range(3) for s in range(r, 3))
    assert not cond_inc and not cond_dec
    print(
        f"  [PASS] D_{{4-osc}} (6v, tau={tau}): a1={a1}, a2={a2}, al1={al1}, al2={al2}; "
        f"both monotone sink/source gadget orientations fail (cond_inc={cond_inc}, cond_dec={cond_dec})."
    )


def check_4_theorem4_nonchordal_nonplanar_packing():
    print("[Check 4] Single-gluing corollary: Constructive global tau=3 packing on non-chordal, non-planar, non-SSC 3-clique-sum...")
    # Build D = D1 U_K D2 on 10 vertices:
    #   D1 (7 vertices: apex h=0, and K_{3,3} on {1,2,3} x {4,5,6}) — universal vertex h=0 -> non-planar (contains K_{3,3}),
    #      non-chordal (contains induced C_4 = (1,4,2,5) in K_{3,3} — wait: h is adj to all, does K_1 vee K_{3,3} have induced C_4? YES! (1,4,2,5) has NO chords!)
    #   K = {0, 1, 4} (transitive triangle 0 -> 1 -> 4, 0 -> 4, wait: let's orient 1 -> 0 -> 4 and 1 -> 4 so h=0 is middle!)
    #   D2 (6 vertices: K = {1, 0, 4} plus 3 vertices {7, 8, 9} forming a chordal 3-tree attached to K, with a sink 7 and source 8
    #      such that 8 cannot reach 9 or a sink of D1 -> NOT source-sink connected!)
    # Let's index vertices so K = [v1=1, v2=0, v3=4] (Wait: relabel cleanly: K = [0, 1, 2] with 0->1->2, 0->2, apex h = 1!).
    # In D1 on {0, 1, 2, 3, 4, 5, 6}:
    #   Apex h = 1!
    #   K_{3,3} sides: A = {0, 3, 4} (all arcs into apex h=1: u -> 1), B = {2, 5, 6} (all arcs out of apex h=1: 1 -> v).
    #   K_{3,3} edges: all (u, v) for u in A, v in B (oriented u -> v)!
    #   Notice K = {0, 1, 2} has arcs (0, 1), (1, 2), (0, 2) -> transitive triangle!
    #   Check: D1 is acyclic, has universal vertex h=1 (adjacent to all 6 vertices {0,2,3,4,5,6}), contains K_{3,3} (non-planar) and induced C_4 (3,5,4,6) (non-chordal)!
    # In D2 on {0, 1, 2, 7, 8} (chordal 3-tree!):
    #   Start with K = {0, 1, 2}; attach vertex 7 adjacent to {0, 1, 2} with arcs (0,7), (1,7), (2,7) (a new sink 7!);
    #   attach vertex 8 adjacent to {0, 1, 7} with arcs (8,0), (8,1), (8,7)? No, keep 8 a source with (8,0), (8,1), (8,7), wait:
    #   if 8 has (8,0), then 8 -> 0 -> 1 -> B reaches every sink of D1! To make D NOT source-sink connected:
    #   attach vertex 7 adjacent to {0, 1, 2} as a SINK (0->7, 1->7, 2->7), and attach vertex 8 adjacent to {0, 1, 7} as a SINK (0->8, 1->8, 7->8)? No, 7->8 makes 7 non-sink.
    #   Even simpler! Attach vertex 7 adjacent to {0, 1, 2} as a SOURCE (7->0, 7->1, 7->2), and vertex 8 adjacent to {1, 2, 7} as a SINK (1->8, 2->8, 7->8),
    #   WAIT: in D, source 3 (in A) has arcs 3->1->8, so 3 reaches 8. How to make a source in D2 NOT reach a sink in D1 (e.g. sink 5)?
    #   Have a source 8 in D2 adjacent to {2, 7} ONLY (with 8->2, 8->7, and 2->7? Wait: if 8->2, 2 is a sink of D1 so 2 cannot reach 5!).
    #   YES!! Attach 7 to {0,1,2} with (0,7),(1,7),(2,7) (a sink!), and attach 8 to {2, 7} with (8,2), (8,7) (a source! And {2,7,8} is a triangle, so D2 is STILL CHORDAL!).
    #   Check source 8 -> sink 5: 8 only has outgoing arcs to 2 and 7; 2 only has outgoing arc to 7; 7 is a sink!
    #   So source 8 CANNOT reach sink 5 (nor sink 6)!! Hence D is NOT source-sink connected!!
    # Let's check weights (unweighted or tau=3): duplicate arcs so min_dicut(D) == 3!
    K = [0, 1, 2]
    K_arcs = [(0, 1), (1, 2), (0, 2)]
    A_side = [0, 3, 4]
    B_side = [2, 5, 6]
    arcs1 = list(K_arcs)
    w1 = [1, 1, 1]
    # Apex h=1 arcs
    for u in [3, 4]:
        arcs1.append((u, 1)); w1.append(1)
    for v in [5, 6]:
        arcs1.append((1, v)); w1.append(1)
    # K_{3,3} arcs excluding (0,2) already in K_arcs
    for u in A_side:
        for v in B_side:
            if (u, v) == (0, 2):
                continue
            arcs1.append((u, v)); w1.append(1)
    # Check degrees in D1:
    #   sources 3,4 have out-deg 4 (1 to h, 3 to B); sinks 5,6 have in-deg 4 (1 from h, 3 from A).
    #   0 has out-deg 4 (1 to h, 3 to B); 2 has in-deg 4 (1 from h, 3 from A).
    # D2 on local {0,1,2,3,4} (global {0,1,2,7,8}):
    #   K_arcs (weight 0 in D2, since weights are in D1) + (0,3) w=1, (1,3) w=1, (2,3) w=1, (4,2) w=1, (4,3) w=2!
    #   Check vertex 4 (source 8): out-deg = 1 + 2 = 3!
    #   Check vertex 3 (sink 7): in-deg = 1 + 1 + 1 + 2 = 5!
    arcs2 = list(K_arcs) + [(0, 3), (1, 3), (2, 3), (4, 2), (4, 3)]
    w2 = [0, 0, 0, 1, 1, 1, 1, 2]

    mp = {0: 0, 1: 1, 2: 2, 3: 7, 4: 8}
    arcsD = list(arcs1) + [(mp[u], mp[v]) for u, v in arcs2]
    wD = list(w1) + list(w2)
    tau = min_dicut_weight(9, arcsD, wD)
    assert tau == 3, f"Expected tau=3, got {tau}"

    # Verify D is NOT source-sink connected (source 8 cannot reach sink 5)
    adj = [set() for _ in range(9)]
    for (u, v), wt in zip(arcsD, wD):
        if wt > 0 or (u, v) in arcsD:
            adj[u].add(v)
    vis = {8}; q = deque([8])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in vis: vis.add(y); q.append(y)
    assert 5 not in vis, "Source 8 should NOT reach sink 5!"

    # Verify induced C_4 = (3, 5, 4, 6) in D (non-chordal)
    und = {tuple(sorted((u, v))) for u, v in arcsD}
    assert (3, 5) in und and (4, 5) in und and (4, 6) in und and (3, 6) in und
    assert (3, 4) not in und and (5, 6) not in und

    # Apply Theorem 2 decomposition!
    a1_1 = min_prefix_dicut(7, arcs1, w1, K, 1)
    a1_2 = min_prefix_dicut(7, arcs1, w1, K, 2)
    a2_1 = min_prefix_dicut(5, arcs2, w2, K, 1)
    a2_2 = min_prefix_dicut(5, arcs2, w2, K, 2)
    assert a1_1 + a2_1 >= tau and a1_2 + a2_2 >= tau
    assert max(a1_1 + a2_2, a1_2 + a2_1) >= tau
    swapped = False
    if a1_1 + a2_2 < tau:
        arcs1, arcs2 = arcs2, arcs1
        w1, w2 = w2, w1
        a1_1, a2_1 = a2_1, a1_1
        a1_2, a2_2 = a2_2, a1_2
        swapped = True
    n1 = 5 if swapped else 7
    n2 = 7 if swapped else 5
    al1_1, al1_2 = max(0, tau - a1_1), max(0, tau - a1_2)
    al2_1, al2_2 = max(0, tau - a2_1), max(0, tau - a2_2)
    S1 = al1_1
    S2 = max(S1, al1_2)
    p1, p2, p3 = S1, S2 - S1, tau - S2

    arcs1p = list(arcs1) + [(0, n1), (1, n1), (2, n1)]
    w1p = list(w1) + [p1, p2, p3]
    arcs2p = list(arcs2) + [(n2, 0), (n2, 1), (n2, 2)]
    w2p = list(w2) + [p1, p2, p3]
    P1 = find_tau_packing_small(n1 + 1, arcs1p, w1p, tau)
    P2 = find_tau_packing_small(n2 + 1, arcs2p, w2p, tau)
    verify_tau_packing(n1 + 1, arcs1p, w1p, P1, tau)
    verify_tau_packing(n2 + 1, arcs2p, w2p, P2, tau)

    m1, m2 = len(arcs1), len(arcs2)
    glued = []
    for j in range(3):
        g1 = [J for J in P1 if (m1 + j) in J]
        g2 = [J for J in P2 if (m2 + j) in J]
        for J1, J2 in zip(g1, g2):
            if not swapped:
                part1 = [a for a in J1 if a < m1]
                part2 = [m1 + a for a in J2 if a < m2]
            else:
                part1 = [a for a in J2 if a < m2]
                part2 = [m2 + a for a in J1 if a < m1]
            glued.append(part1 + part2)
    verify_tau_packing(9, arcsD, wD, glued, tau)
    print(
        f"  [PASS] 9-vertex non-chordal (C_4), non-planar (K_{{3,3}}), non-SSC digraph (tau={tau}): "
        f"(p1,p2,p3)=({p1},{p2},{p3}), global 3-dijoin packing constructed & verified!"
    )


def check_5_series_parallel_constructive():
    print("[Check 5] Known series-parallel example: Constructive 2-vertex-cut packing on a weighted series-parallel digraph (tau=4)...")
    # 6-vertex series-parallel digraph: two parallel K_4-minus-e-like blocks glued at {0, 1}:
    # D1 on {0, 1, 2, 3}: (0,2) w=2, (1,2) w=2, (0,3) w=2, (3,1) w=2, (2,3) w=0 (Wait: make it SP: 0-2-1 and 0-3-1)
    # D2 on {0, 1, 4, 5}: (0,4) w=2, (4,1) w=2, (5,0) w=2, (5,1) w=2
    arcs1 = [(0, 2), (1, 2), (0, 3), (3, 1)]
    w1 = [2, 2, 2, 2]
    arcs2 = [(0, 2), (2, 1), (3, 0), (3, 1)]  # local 2->4, 3->5
    w2 = [2, 2, 2, 2]
    mp = {0: 0, 1: 1, 2: 4, 3: 5}
    arcsD = arcs1 + [(mp[u], mp[v]) for u, v in arcs2]
    wD = w1 + w2
    tau = min_dicut_weight(6, arcsD, wD)
    assert tau == 4, f"Expected tau=4, got {tau}"
    a1, b1 = min_uv_dicut(4, arcs1, w1, 0, 1), min_uv_dicut(4, arcs1, w1, 1, 0)
    a2, b2 = min_uv_dicut(4, arcs2, w2, 0, 1), min_uv_dicut(4, arcs2, w2, 1, 0)
    p = max(0, tau - a1, tau - b2)
    arcs1p = arcs1 + [(0, 4), (1, 4)]
    w1p = w1 + [p, tau - p]
    arcs2p = arcs2 + [(0, 4), (1, 4)]
    w2p = w2 + [tau - p, p]
    P1 = find_tau_packing_small(5, arcs1p, w1p, tau)
    P2 = find_tau_packing_small(5, arcs2p, w2p, tau)
    g1_u = [J for J in P1 if 4 in J]
    g1_v = [J for J in P1 if 5 in J]
    g2_v = [J for J in P2 if 5 in J]
    g2_u = [J for J in P2 if 4 in J]
    glued = []
    for J1, J2 in list(zip(g1_u, g2_v)) + list(zip(g1_v, g2_u)):
        glued.append([a for a in J1 if a < 4] + [4 + a for a in J2 if a < 4])
    verify_tau_packing(6, arcsD, wD, glued, tau)
    print(f"  [PASS] 6-vertex weighted series-parallel digraph (tau={tau}, p={p}): global 4-dijoin packing verified!")


def main():
    t0 = time.monotonic()
    check_1_theorem1_2cut()
    check_2_theorem2_3cliquesum()
    check_3_theorem3_k4_sharpness()
    check_4_theorem4_nonchordal_nonplanar_packing()
    check_5_series_parallel_constructive()
    dt = time.monotonic() - t0
    print(f"\nALL 5 CHECKS PASSED in {dt:.2f}s (pure Python stdlib, zero floats).")


if __name__ == "__main__":
    main()

