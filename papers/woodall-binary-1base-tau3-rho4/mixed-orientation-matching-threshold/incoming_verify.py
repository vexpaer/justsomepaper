#!/usr/bin/env python3
"""
Independent pure-stdlib verifier for R400:
Mixed-Orientation Source-Sink Connectivity Threshold (2d - 1) and
Real Non-Direct Cluster Mixed Obstructions to Weighted Edmonds-Giles.

Deterministic seed: 20261225
Zero external dependencies (Python 3 standard library only).
"""

import random
import time
from collections import Counter

SEED = 20261225


def kosaraju_sccs(n, arcs):
    adj = [[] for _ in range(n)]
    radj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
        radj[v].append(u)
    vis = [False] * n
    order = []
    for i in range(n):
        if not vis[i]:
            stack = [(i, 0)]
            vis[i] = True
            while stack:
                u, idx = stack[-1]
                if idx < len(adj[u]):
                    stack[-1] = (u, idx + 1)
                    v = adj[u][idx]
                    if not vis[v]:
                        vis[v] = True
                        stack.append((v, 0))
                else:
                    order.append(u)
                    stack.pop()
    comp = [-1] * n
    cid = 0
    for i in reversed(order):
        if comp[i] == -1:
            stack = [i]
            comp[i] = cid
            while stack:
                u = stack.pop()
                for v in radj[u]:
                    if comp[v] == -1:
                        comp[v] = cid
                        stack.append(v)
            cid += 1
    return cid, comp


def is_source_sink_connected(n, arcs):
    cid, comp = kosaraju_sccs(n, arcs)
    cadj = [set() for _ in range(cid)]
    indeg = [0] * cid
    outdeg = [0] * cid
    for u, v in arcs:
        cu, cv = comp[u], comp[v]
        if cu != cv and cv not in cadj[cu]:
            cadj[cu].add(cv)
            outdeg[cu] += 1
            indeg[cv] += 1
    sources = [c for c in range(cid) if indeg[c] == 0]
    sinks = [c for c in range(cid) if outdeg[c] == 0]
    for s in sources:
        reach = {s}
        q = [s]
        for u in q:
            for v in cadj[u]:
                if v not in reach:
                    reach.add(v)
                    q.append(v)
        for t in sinks:
            if t not in reach:
                return False, cid, len(sources), len(sinks)
    return True, cid, len(sources), len(sinks)


def max_bipartite_matching(edges, left_nodes):
    adj = {u: [] for u in left_nodes}
    for u, v in edges:
        adj[u].append(v)
    match_r = {}

    def dfs(u, vis):
        for v in adj[u]:
            if v not in vis:
                vis.add(v)
                if v not in match_r or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False

    res = 0
    for u in left_nodes:
        if dfs(u, set()):
            res += 1
    return res


def exact_tau_bruteforce(n, arcs, weights):
    """Exhaustively enumerate all 2^n - 2 nonempty proper subsets."""
    min_w = 10**9
    critical_shores = []
    # Precompute in-masks for predecessor-closedness: u->v means if v in U then u in U
    pred_mask = [0] * n
    for u, v in arcs:
        pred_mask[v] |= (1 << u)
    w1_arcs = [(idx, u, v) for idx, (u, v) in enumerate(arcs) if weights[idx] > 0]
    dicuts_count = 0
    for mask in range(1, (1 << n) - 1):
        ok = True
        for v in range(n):
            if (mask >> v) & 1:
                if (pred_mask[v] & mask) != pred_mask[v]:
                    ok = False
                    break
        if not ok:
            continue
        dicuts_count += 1
        cut_w = 0
        for idx, u, v in w1_arcs:
            if ((mask >> u) & 1) and not ((mask >> v) & 1):
                cut_w += weights[idx]
        if cut_w < min_w:
            min_w = cut_w
        if cut_w <= 3:
            critical_shores.append((mask, cut_w))
    return min_w, dicuts_count, critical_shores


def exact_tau_mincut_condensation(n, arcs, weights):
    """Exact tau via all-pairs min-cut on the condensation DAG."""
    cid, comp = kosaraju_sccs(n, arcs)
    INF = 10**6
    base = [{} for _ in range(cid)]
    for idx, (u, v) in enumerate(arcs):
        cu, cv = comp[u], comp[v]
        if cu != cv:
            base[cu][cv] = base[cu].get(cv, 0) + weights[idx]
            base[cv][cu] = INF

    def min_cut_st(src, snk):
        cap = [dict(d) for d in base]
        for u in range(cid):
            for v in list(cap[u].keys()):
                cap[v].setdefault(u, 0)
        flow = 0
        while flow < 5:
            par = [-1] * cid
            par[src] = src
            q = [src]
            for u in q:
                if u == snk:
                    break
                for v, c in cap[u].items():
                    if c > 0 and par[v] == -1:
                        par[v] = u
                        q.append(v)
            if par[snk] == -1:
                break
            aug = INF
            v = snk
            while v != src:
                u = par[v]
                aug = min(aug, cap[u][v])
                v = u
            v = snk
            while v != src:
                u = par[v]
                cap[u][v] -= aug
                cap[v][u] += aug
                v = u
            flow += aug
        return flow

    min_tau = INF
    for u in range(cid):
        for v in range(cid):
            if u != v:
                val = min_cut_st(u, v)
                if val < min_tau:
                    min_tau = val
    return min_tau, cid, comp


def exhaustive_2coloring_check(w1_arcs, target_shores):
    """Exhaustively check all 2^k 2-colorings of weight-1 arcs against predecessor-closed shores."""
    k = len(w1_arcs)
    # Precompute bitmask of w1 arcs leaving each shore
    shore_arc_masks = []
    for U in target_shores:
        m = 0
        for idx, (u, v) in enumerate(w1_arcs):
            if (u in U) and (v not in U):
                m |= (1 << idx)
        assert m != 0, "Empty cut on target shore!"
        shore_arc_masks.append(m)
    valid_colorings = 0
    for col in range(1 << k):
        ok = True
        for m in shore_arc_masks:
            # Must contain at least one 0-colored arc and at least one 1-colored arc
            has1 = (col & m) != 0
            has0 = ((~col) & m) != 0
            if not (has1 and has0):
                ok = False
                break
        if ok:
            valid_colorings += 1
    return valid_colorings, shore_arc_masks


def verify_part1_matching_threshold(rng):
    print("=== PART 1: Mixed-Orientation Source-Sink Connectivity Threshold (2d - 1) ===")
    # 1a. d = 0 (H = empty): every mixed orientation of K_{p,q} is source-sink connected
    d0_tested = 0
    for p, q in [(1, 1), (1, 3), (2, 2), (2, 4), (3, 3), (4, 5)]:
        for _ in range(60):
            arcs = []
            for i in range(p):
                for j in range(q):
                    if rng.random() < 0.5:
                        arcs.append((i, p + j))
                    else:
                        arcs.append((p + j, i))
            ssc, _, _, _ = is_source_sink_connected(p + q, arcs)
            assert ssc, f"d=0 failed at ({p},{q})"
            d0_tested += 1
    print(f"  [OK] d=0 (H=empty): {d0_tested} random mixed orientations all source-sink connected.")

    # 1b. d >= 1 sufficiency at nu(F) >= 2d - 1 and nu(R) >= 2d - 1, p, q >= 2d + 1
    suf_tested = 0
    blowup_tested = 0
    for d in [1, 2, 3, 4, 5, 6]:
        for p, q in [(2 * d + 1, 2 * d + 1), (2 * d + 1, 2 * d + 3)]:
            for trial in range(120):
                H = set()
                degS = [0] * p
                degT = [0] * q
                pairs = [(i, j) for i in range(p) for j in range(q)]
                rng.shuffle(pairs)
                for i, j in pairs:
                    if degS[i] < d and degT[j] < d and rng.random() < 0.75:
                        H.add((i, j))
                        degS[i] += 1
                        degT[j] += 1
                avail = [(i, j) for i in range(p) for j in range(q) if (i, j) not in H]
                rng.shuffle(avail)
                # Build disjoint forward matching MF and backward matching MR of size 2d - 1
                usedS_r, usedT_r = set(), set()
                MR = []
                for i, j in avail:
                    if i not in usedS_r and j not in usedT_r:
                        usedS_r.add(i)
                        usedT_r.add(j)
                        MR.append((i, j))
                        if len(MR) == 2 * d - 1:
                            break
                if len(MR) < 2 * d - 1:
                    continue
                MR_set = set(MR)
                rem_avail = [e for e in avail if e not in MR_set]
                rng.shuffle(rem_avail)
                usedS_f, usedT_f = set(), set()
                MF = []
                for i, j in rem_avail:
                    if i not in usedS_f and j not in usedT_f:
                        usedS_f.add(i)
                        usedT_f.add(j)
                        MF.append((i, j))
                        if len(MF) == 2 * d - 1:
                            break
                if len(MF) < 2 * d - 1:
                    continue
                MF_set = set(MF)
                rev_prob = rng.choice([0.0, 0.1, 0.3, 0.5, 0.9, 1.0])
                arcs = []
                for i, j in avail:
                    if (i, j) in MR_set:
                        arcs.append((p + j, i))
                    elif (i, j) in MF_set:
                        arcs.append((i, p + j))
                    else:
                        if rng.random() < rev_prob:
                            arcs.append((p + j, i))
                        else:
                            arcs.append((i, p + j))
                ssc, _, _, _ = is_source_sink_connected(p + q, arcs)
                assert ssc, f"Sufficiency failed at d={d}, p={p}, q={q}"
                suf_tested += 1
                # Also test non-singleton cluster blow-up on 10% of instances for d <= 3
                if d <= 3 and trial < 12:
                    sizes = [rng.randint(1, 3) for _ in range(p + q)]
                    offs = [0]
                    for sz in sizes:
                        offs.append(offs[-1] + sz)
                    barcs = []
                    for u, v in arcs:
                        for a in range(offs[u], offs[u + 1]):
                            for b in range(offs[v], offs[v + 1]):
                                barcs.append((a, b))
                    bssc, _, _, _ = is_source_sink_connected(offs[-1], barcs)
                    assert bssc, f"Blow-up failed at d={d}, p={p}, q={q}"
                    blowup_tested += 1
    print(f"  [OK] d=1..6 sufficiency (nu(F), nu(R) >= 2d-1): {suf_tested} cluster + {blowup_tested} blow-up instances all source-sink connected.")

    # 1c. Sharpness at 2d - 2 for every d in 2..20
    sharp_tested = 0
    for d in range(2, 21):
        for p, q in [(2 * d + 1, 2 * d + 1), (2 * d + 1, 3 * d)]:
            H = {(i, j) for i in range(d) for j in range(d)}
            R = set()
            for k in range(1, d):
                R.add((d - 1 + k, k))
                R.add((k, d - 1 + k))
            assert len(R) == 2 * d - 2
            assert len(R & H) == 0
            F = [(i, j) for i in range(p) for j in range(q) if (i, j) not in H and (i, j) not in R]
            nu_R = max_bipartite_matching(list(R), range(p))
            nu_F = max_bipartite_matching(F, range(p))
            assert nu_R == 2 * d - 2 and nu_F >= 2 * d - 1
            arcs = [(p + j, i) for (i, j) in R] + [(i, p + j) for (i, j) in F]
            ssc, _, _, _ = is_source_sink_connected(p + q, arcs)
            assert not ssc, f"Sharpness failed at d={d}, p={p}, q={q}"
            sharp_tested += 1
    print(f"  [OK] d=2..20 sharpness (H=K_{{d,d}}, nu(R)=2d-2, nu(F)>=2d-1): {sharp_tested} instances all NOT source-sink connected.")


def build_obstruction1():
    S0 = [0, 1, 2, 3, 4, 5, 15, 16, 17]
    T0 = [6, 7, 8, 9, 10, 11, 12, 13, 14]
    w1 = [
        (0, 6), (0, 7), (1, 7),
        (2, 8), (2, 9), (3, 9),
        (4, 10), (4, 11), (5, 11),
    ]
    UA0 = {0, 6, 2, 8, 4, 10}
    UB0 = {0, 6, 2, 3, 9, 5}
    UC0 = {1, 2, 8, 4, 5, 11}
    UD0 = {0, 1, 7, 3, 4, 10}
    subdiv = [
        (0, 12, 3), (2, 13, 5), (4, 14, 1),
        (6, 15, 9), (8, 16, 11), (10, 17, 7),
    ]

    def ext(U0):
        U = set(U0)
        for u, m, v in subdiv:
            if v in U0:
                U.add(m)
        return U

    shores = [ext(U0) for U0 in [UA0, UB0, UC0, UD0]]
    shores += [{0}, {2}, {4}, set(range(18)) - {7}, set(range(18)) - {9}, set(range(18)) - {11}]

    present = set(w1)
    arcs = list(w1)
    weights = [1] * len(w1)
    for u, m, v in subdiv:
        for a, b in [(u, m), (m, v)]:
            i, j = (a, b) if a in S0 else (b, a)
            assert (i, j) not in present
            present.add((i, j))
            arcs.append((a, b))
            weights.append(0)
    # Add all shore-compatible S->T arcs, then T->S arcs (no antiparallel pairs)
    for u in range(18):
        for v in range(18):
            if (u in S0) == (v in S0):
                continue
            i, j = (u, v) if u in S0 else (v, u)
            if (i, j) in present:
                continue
            if all(not (u not in U and v in U) for U in shores):
                if u in S0:
                    present.add((i, j))
                    arcs.append((u, v))
                    weights.append(0)
    for u in range(18):
        for v in range(18):
            if (u in S0) == (v in S0):
                continue
            i, j = (u, v) if u in S0 else (v, u)
            if (i, j) in present:
                continue
            if all(not (u not in U and v in U) for U in shores):
                if u in T0:
                    present.add((i, j))
                    arcs.append((u, v))
                    weights.append(0)
    return S0, T0, w1, arcs, weights, shores, present


def verify_part2_obstructions():
    print("\n=== PART 2: Real Non-Direct Cluster Mixed Obstructions (tau=2, nu=1) ===")

    # --- Obstruction 1: Purely bipartite acyclic mixed K_{9,9} - H (Delta(H) = 6) ---
    S0, T0, w1, arcs1, weights1, shores1, present1 = build_obstruction1()
    S0_set, T0_set = set(S0), set(T0)
    for u, v in arcs1:
        assert (u in S0_set) != (v in S0_set), "Non-bipartite arc in Obstruction 1!"
    missing1 = [(i, j) for i in S0 for j in T0 if (i, j) not in present1]
    degS1 = Counter(i for i, j in missing1)
    degT1 = Counter(j for i, j in missing1)
    delta1 = max(max(degS1.values()), max(degT1.values()))
    F1 = [(u, v) for u, v in arcs1 if u in S0_set]
    R1 = [(v, u) for u, v in arcs1 if u in T0_set]
    nuF1 = max_bipartite_matching(F1, S0)
    nuR1 = max_bipartite_matching(R1, S0)
    cid1, _ = kosaraju_sccs(18, arcs1)
    assert cid1 == 18, "Obstruction 1 must be acyclic!"
    tau1, dicut_cnt1, _ = exact_tau_bruteforce(18, arcs1, weights1)
    assert tau1 == 2, f"Expected tau=2, got {tau1}"
    # Verify all 10 shores are predecessor-closed in arcs1
    for U in shores1:
        for u, v in arcs1:
            assert not (u not in U and v in U), "Target shore not predecessor-closed!"
    valid1, _ = exhaustive_2coloring_check(w1, shores1)
    assert valid1 == 0, f"Expected 0 valid 2-colorings, got {valid1}"
    print(f"  [OK] Obstruction 1 (purely bipartite acyclic K_{{9,9}}-H): |A|={len(arcs1)} (|F|={len(F1)}, |R|={len(R1)}, nu(F)={nuF1}, nu(R)={nuR1}), |H|={len(missing1)}, Delta(H)={delta1}, 18 SCCs, exhaustive 2^18-2 audit ({dicut_cnt1} shores): exact tau={tau1}, exhaustive 2^9=512 colorings: {valid1} valid (nu=1 < 2).")

    # --- Obstruction 2: Arbitrary non-singleton cluster blow-up K_{18,18} - H ---
    S2 = set(S0)
    T2 = set(T0)
    arcs2 = list(arcs1)
    weights2 = list(weights1)
    nxt = 18
    scc_groups = {}
    for s in [0, 2, 4]:
        sp, a, b = nxt, nxt + 1, nxt + 2
        nxt += 3
        S2.add(sp); T2.add(a); T2.add(b)
        arcs2 += [(s, a), (a, sp), (sp, b), (b, s)]
        weights2 += [0, 0, 0, 0]
        scc_groups[s] = [s, sp, a, b]
    for t in [7, 9, 11]:
        tp, c, d = nxt, nxt + 1, nxt + 2
        nxt += 3
        T2.add(tp); S2.add(c); S2.add(d)
        arcs2 += [(t, c), (c, tp), (tp, d), (d, t)]
        weights2 += [0, 0, 0, 0]
        scc_groups[t] = [t, tp, c, d]
    assert len(S2) == 18 and len(T2) == 18
    pairs2 = set()
    for u, v in arcs2:
        assert (u in S2) != (v in S2), "Non-bipartite arc in Obstruction 2!"
        i, j = (u, v) if u in S2 else (v, u)
        assert (i, j) not in pairs2, "Antiparallel pair in Obstruction 2!"
        pairs2.add((i, j))

    # Test two non-singleton blow-ups: uniform size 2 (72 verts) and heterogeneous sizes 1..4 (90 verts)
    blowup_configs = [
        ("uniform_sz2", [2] * 36),
        ("hetero_sz1to4", [1 + (i % 4) for i in range(36)]),
    ]
    for cname, sizes in blowup_configs:
        offs = [0]
        for sz in sizes:
            offs.append(offs[-1] + sz)
        N_b = offs[-1]
        barcs = []
        bw = []
        bw1 = []
        for idx, (u, v) in enumerate(arcs2):
            for a in range(offs[u], offs[u + 1]):
                for b in range(offs[v], offs[v + 1]):
                    barcs.append((a, b))
                    wt = weights2[idx] if (a == offs[u] and b == offs[v]) else 0
                    bw.append(wt)
                    if wt == 1:
                        bw1.append((a, b))
        assert len(bw1) == 9
        tau_b, cid_b, _ = exact_tau_mincut_condensation(N_b, barcs, bw)
        assert tau_b == 2, f"Obstruction 2 ({cname}) expected tau=2, got {tau_b}"
        # Lift the 10 critical shores to the blow-up (include all vertices of every cluster in U and its SCC partners)
        lifted_shores = []
        for U in shores1:
            LU = set()
            for v in U:
                for cl in scc_groups.get(v, [v]):
                    for x in range(offs[cl], offs[cl + 1]):
                        LU.add(x)
            # Verify predecessor-closedness in barcs
            for u, v in barcs:
                assert not (u not in LU and v in LU), f"Lifted shore failed in {cname}!"
            lifted_shores.append(LU)
        valid_b, _ = exhaustive_2coloring_check(bw1, lifted_shores)
        assert valid_b == 0
        print(f"  [OK] Obstruction 2 blow-up ({cname}, 18x18 clusters, {N_b} vertices, {len(barcs)} arcs, {cid_b} SCCs): exact min-cut tau={tau_b}, exhaustive 2^9=512 colorings: {valid_b} valid (nu=1 < 2).")

    # --- Obstruction 3: Direct bipartite K_{6,6} - H (Delta(H)=4) + 1-regular internal zero-weight matching ---
    S3 = set(range(6))
    T3 = set(range(6, 12))
    UA3 = {0, 6, 2, 8, 4, 10}
    UB3 = {0, 6, 2, 3, 9, 5}
    UC3 = {1, 2, 8, 4, 5, 11}
    UD3 = {0, 1, 7, 3, 4, 10}
    shores3 = [UA3, UB3, UC3, UD3, {0}, {2}, {4}, set(range(12)) - {7}, set(range(12)) - {9}, set(range(12)) - {11}]
    # Direct bipartite w=0 arcs (9 arcs, all S->T):
    fwd_w0_3 = [(0, 9), (0, 10), (1, 11), (2, 6), (2, 11), (3, 7), (4, 7), (4, 8), (5, 9)]
    # 1-regular internal w=0 matchings (3 in S, 3 in T):
    int_w0_3 = [(0, 3), (2, 5), (4, 1), (6, 9), (8, 11), (10, 7)]
    arcs3 = w1 + fwd_w0_3 + int_w0_3
    weights3 = [1] * 9 + [0] * (len(fwd_w0_3) + len(int_w0_3))
    # Verify ALL bipartite arcs go strictly S -> T
    bip_pairs3 = set()
    for u, v in w1 + fwd_w0_3:
        assert u in S3 and v in T3
        bip_pairs3.add((u, v))
    missing3 = [(i, j) for i in S3 for j in T3 if (i, j) not in bip_pairs3]
    delta3 = max(max(Counter(i for i, j in missing3).values()), max(Counter(j for i, j in missing3).values()))
    assert delta3 == 4 and len(missing3) == 18
    # Verify internal arcs are 1-regular matching in S and in T
    in_S_int = [(u, v) for u, v in int_w0_3 if u in S3 and v in S3]
    in_T_int = [(u, v) for u, v in int_w0_3 if u in T3 and v in T3]
    assert len(in_S_int) == 3 and len(in_T_int) == 3
    assert len({u for u, v in in_S_int} | {v for u, v in in_S_int}) == 6
    assert len({u for u, v in in_T_int} | {v for u, v in in_T_int}) == 6
    tau3, dicut_cnt3, _ = exact_tau_bruteforce(12, arcs3, weights3)
    assert tau3 == 2, f"Obstruction 3 expected tau=2, got {tau3}"
    for U in shores3:
        for u, v in arcs3:
            assert not (u not in U and v in U), "Obstruction 3 shore not predecessor-closed!"
    valid3, _ = exhaustive_2coloring_check(w1, shores3)
    assert valid3 == 0
    print(f"  [OK] Obstruction 3 (direct K_{{6,6}}-H, Delta(H)={delta3}, + 6 internal 1-regular w=0 arcs): |A|={len(arcs3)}, exhaustive 2^12-2 audit ({dicut_cnt3} shores): exact tau={tau3}, exhaustive 2^9=512 colorings: {valid3} valid (nu=1 < 2).")


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    verify_part1_matching_threshold(rng)
    verify_part2_obstructions()
    dt = time.time() - t0
    print(f"\nALL_CHECKS_PASSED in {dt:.2f}s (seed={SEED}).")


if __name__ == "__main__":
    main()
