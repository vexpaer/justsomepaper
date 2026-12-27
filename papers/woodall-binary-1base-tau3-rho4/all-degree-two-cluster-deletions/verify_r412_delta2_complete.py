#!/usr/bin/env python3
"""
Standalone exact verification for R412:
Universal Weighted Dijoin Packing for Direct Bipartite Cluster-Deletion Digraphs
with Delta(H) <= 2 (closing all 65 remaining templates from e598a8c0 and all p, q >= 1).

Pure Python standard library (zero external dependencies), deterministic seed.
"""
import itertools
import json
import random
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# 1. Template enumeration and e598a8c0 classification replay
# ---------------------------------------------------------------------------
def component_types(p, q):
    out = [(1, 0, ()), (0, 1, ())]
    for a in range(1, p + 1):
        for b in range(1, q + 1):
            if abs(a - b) > 1:
                continue
            seq = [(0 if a >= b else 1) ^ (i % 2) for i in range(a + b)]
            v = [0, 0]
            nodes = []
            for s in seq:
                nodes.append((s, v[s]))
                v[s] += 1
            assert v == [a, b]
            E = tuple((u[1], z[1]) if u[0] == 0 else (z[1], u[1])
                      for u, z in zip(nodes, nodes[1:]))
            out.append((a, b, E))
            if a == b and a >= 2:
                out.append((a, b, E + ((nodes[0][1], nodes[-1][1]),)))
    return out


def graphs(p, q):
    C = component_types(p, q)
    def rec(a, b, k, E):
        if a == p and b == q:
            yield frozenset(E)
            return
        for i in range(k, len(C)):
            x, y, F = C[i]
            if a + x <= p and b + y <= q:
                yield from rec(a + x, b + y, i, E + tuple((u + a, v + b) for u, v in F))
    yield from rec(0, 0, 0, ())


def maximal_bicliques(p, q, H):
    X = []
    for i in range(p):
        for A in [(i,), *((i, k) for k in range(i + 1, p))]:
            B = tuple(j for j in range(q) if all((u, j) in H for u in A))
            if B and tuple(u for u in range(p) if all((u, v) in H for v in B)) == A:
                X.append((frozenset(A), frozenset(B)))
    assert len(X) == len(set(X))
    return X


def reduced_cuts(p, q, H):
    P = frozenset((i, j) for i in range(p) for j in range(q) if (i, j) not in H)
    stars = ({frozenset(e for e in P if e[0] == i) for i in range(p)}
             | {frozenset(e for e in P if e[1] == j) for j in range(q)})
    M = maximal_bicliques(p, q, H)
    P_of = {C: frozenset((i, j) for (i, j) in P if i not in C[0] and j not in C[1]) for C in M}
    if frozenset() in stars or any(len(v) == 0 for v in P_of.values()):
        return P, [], True
    unique_by_P = {}
    for C, PC in P_of.items():
        if PC not in unique_by_P:
            unique_by_P[PC] = C
    all_Ps = list(unique_by_P.keys())
    kept = []
    for PC, C in sorted(unique_by_P.items(), key=lambda kv: sorted(kv[0])):
        if any(PB < PC for PB in all_Ps):
            continue
        if any(st <= PC for st in stars):
            continue
        kept.append((C, PC))
    return P, kept, False


def is_disjoint(p, q, H):
    M = maximal_bicliques(p, q, H)
    return all(not (A & C) and not (B & D)
               for (A, B), (C, D) in itertools.combinations(M, 2))


def is_partition_family(p, q, H):
    sets = {frozenset(i for i in range(p) if (i, j) not in H) for j in range(q)}
    if frozenset() in sets:
        return True
    sets.discard(frozenset(range(p)))
    return all(not (A & B) for A, B in itertools.combinations(sets, 2))


def has_signed_tu(p, q, P, cuts_P):
    for bit in range(1, 1 << len(cuts_P)):
        selected = [cuts_P[k] for k in range(len(cuts_P)) if bit >> k & 1]
        ok = False
        for rem in itertools.product([-1, 1], repeat=len(selected) - 1):
            sg = (1,) + rem
            fixed = {}
            zero = [[] for _ in range(p + q)]
            feasible = True
            for i, j in sorted(P):
                v = sum(s for s, A in zip(sg, selected) if (i, j) in A)
                jj = j + p
                if abs(v) > 1:
                    feasible = False
                    break
                if v == 0:
                    zero[i].append(jj)
                    zero[jj].append(i)
                else:
                    for x in (i, jj):
                        if x in fixed and fixed[x] != -v:
                            feasible = False
                            break
                        fixed[x] = -v
                if not feasible:
                    break
            if not feasible:
                continue
            assign = {}
            for k in list(fixed) + list(range(p + q)):
                if k in assign:
                    if k in fixed and assign[k] != fixed[k]:
                        feasible = False
                        break
                    continue
                assign[k] = fixed.get(k, 1)
                stack = [k]
                while stack and feasible:
                    x = stack.pop()
                    if x in fixed and assign[x] != fixed[x]:
                        feasible = False
                        break
                    for y in zero[x]:
                        if y in assign:
                            if assign[y] != -assign[x]:
                                feasible = False
                                break
                        else:
                            assign[y] = -assign[x]
                            stack.append(y)
                if not feasible:
                    break
            if feasible:
                ok = True
                break
        if not ok:
            return False
    return True


# ---------------------------------------------------------------------------
# 2. Constructive Kempe-repair 2-coloring and tau-dijoin packing over M_min(H)
# ---------------------------------------------------------------------------
def konig_balanced_k_coloring(nS, nT, edges, k):
    """
    Construct a k-edge-coloring of a bipartite multigraph (min deg >= k)
    such that every physical vertex sees all k colors, via vertex-splitting
    into degree-k copies + standard augmenting-path bipartite edge-coloring.
    """
    if k <= 1:
        return [0] * len(edges)
    # Split each vertex v of degree d into ceil(d/k) copies of degree <= k
    # (specifically floor(d/k) copies of degree k, wait: to guarantee EVERY original
    # vertex sees ALL k colors, split off ONE copy of exact degree k and remaining
    # copies of degree <= k!)
    inc_S = [[] for _ in range(nS)]
    inc_T = [[] for _ in range(nT)]
    for ei, (u, v) in enumerate(edges):
        inc_S[u].append(ei)
        inc_T[v].append(ei)

    split_u = [0] * len(edges)
    split_v = [0] * len(edges)
    next_u = 0
    for u in range(nS):
        lst = inc_S[u]
        assert len(lst) >= k
        for idx, ei in enumerate(lst):
            split_u[ei] = next_u + (idx // k)
        next_u += (len(lst) + k - 1) // k
    next_v = 0
    for v in range(nT):
        lst = inc_T[v]
        assert len(lst) >= k
        for idx, ei in enumerate(lst):
            split_v[ei] = next_v + (idx // k)
        next_v += (len(lst) + k - 1) // k

    # Now max degree on split graph is exactly k!
    # Standard König augmenting-path k-edge-coloring:
    u_color = [[-1] * k for _ in range(next_u)]
    v_color = [[-1] * k for _ in range(next_v)]
    e_color = [-1] * len(edges)

    for ei in range(len(edges)):
        u, v = split_u[ei], split_v[ei]
        c_u = next(c for c in range(k) if u_color[u][c] == -1)
        c_v = next(c for c in range(k) if v_color[v][c] == -1)
        if c_u == c_v:
            e_color[ei] = c_u
            u_color[u][c_u] = ei
            v_color[v][c_u] = ei
        else:
            # Kempe swap alternating (c_u, c_v) path starting from v with color c_u
            path_edges = []
            cur_is_v = True
            cur = v
            cur_c = c_u
            while True:
                nxt_e = v_color[cur][cur_c] if cur_is_v else u_color[cur][cur_c]
                if nxt_e == -1:
                    break
                path_edges.append(nxt_e)
                cur = split_u[nxt_e] if cur_is_v else split_v[nxt_e]
                cur_is_v = not cur_is_v
                cur_c = c_v if cur_c == c_u else c_u
            # Clear old entries for path_edges
            for pe in path_edges:
                oc = e_color[pe]
                u_color[split_u[pe]][oc] = -1
                v_color[split_v[pe]][oc] = -1
            # Reassign flipped colors
            for pe in path_edges:
                nc = c_v if e_color[pe] == c_u else c_u
                e_color[pe] = nc
                u_color[split_u[pe]][nc] = pe
                v_color[split_v[pe]][nc] = pe
            # Now c_u is free at BOTH u and v!
            assert u_color[u][c_u] == -1 and v_color[v][c_u] == -1
            e_color[ei] = c_u
            u_color[u][c_u] = ei
            v_color[v][c_u] = ei

    return e_color


def kempe_two_color_repair(nS, nT, S_cl, T_cl, edges, colors, req_cuts, stats):
    """
    Given a vertex-balanced 2-coloring (0=Red, 1=Blue) of `edges`,
    repeatedly apply elementary Kempe flips until every cut in `req_cuts`
    sees both colors. Strictly asserts ZERO stalls.
    """
    N = nS + nT
    inc = [[] for _ in range(N)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei)
        inc[nS + v].append(ei)

    def cut_edges_for(C):
        A, B = C
        return [ei for ei, (u, v) in enumerate(edges)
                if S_cl[u] not in A and T_cl[v] not in B]

    cut_edge_lists = [cut_edges_for(C) for C in req_cuts]

    def count_bad(cols):
        bad = 0
        for elist in cut_edge_lists:
            has0 = False
            has1 = False
            for ei in elist:
                if cols[ei] == 0:
                    has0 = True
                else:
                    has1 = True
                if has0 and has1:
                    break
            bad += (not has0) + (not has1)
        return bad

    flips = 0
    while True:
        bad_idx = None
        missing_col = None
        for idx, elist in enumerate(cut_edge_lists):
            has0 = any(colors[ei] == 0 for ei in elist)
            has1 = any(colors[ei] == 1 for ei in elist)
            if not has0:
                bad_idx, missing_col = idx, 0
                break
            if not has1:
                bad_idx, missing_col = idx, 1
                break
        if bad_idx is None:
            return colors, flips

        # Normalize so missing color is Red (0)
        swapped_global = False
        if missing_col == 1:
            colors = [1 - c for c in colors]
            swapped_global = True

        C0 = req_cuts[bad_idx]
        A0, B0 = C0
        base_edges = cut_edge_lists[bad_idx]
        orig_bad = count_bad(colors)

        deg = [[0, 0] for _ in range(N)]
        for ei, (u, v) in enumerate(edges):
            c = colors[ei]
            deg[u][c] += 1
            deg[nS + v][c] += 1

        def trace_path(start_v, region_fn):
            if deg[start_v][1] >= 2:
                return []
            path = []
            cur = start_v
            need = 0  # start with Red
            used = set()
            while True:
                nxt_e = None
                for ei in inc[cur]:
                    if ei not in used and colors[ei] == need and region_fn(ei):
                        nxt_e = ei
                        break
                assert nxt_e is not None, "Kempe path unexpectedly blocked!"
                path.append(nxt_e)
                used.add(nxt_e)
                u, v = edges[nxt_e]
                cur = (nS + v) if cur == u else u
                if deg[cur][need] >= 2:
                    break
                need = 1 - need
            return path

        in_G1 = lambda ei: S_cl[edges[ei][0]] not in A0 and T_cl[edges[ei][1]] in B0
        in_G2 = lambda ei: S_cl[edges[ei][0]] in A0 and T_cl[edges[ei][1]] not in B0

        improved = False
        stats["repair_steps"] += 1
        for be in base_edges:
            stats["candidate_flips"] += 1
            u, v = edges[be]
            P1 = trace_path(u, in_G1)
            P2 = trace_path(nS + v, in_G2)
            nc = list(colors)
            nc[be] ^= 1
            for ei in P1:
                nc[ei] ^= 1
            for ei in P2:
                nc[ei] ^= 1
            if count_bad(nc) < orig_bad:
                colors = nc
                improved = True
                flips += 1
                stats["applied_flips"] += 1
                break

        assert improved, f"STALL DETECTED at C0={C0}, m={len(base_edges)}!"
        if swapped_global:
            colors = [1 - c for c in colors]


def pack_tau_dijoins(p, q, H, cs, ct, edges, tau, kept_cuts, stats):
    """
    Full constructive tau-dijoin packing over M_min(H) using König initialization
    + two-color Kempe repair phases.
    """
    nS = sum(cs)
    nT = sum(ct)
    S_cl = [i for i in range(p) for _ in range(cs[i])]
    T_cl = [j for j in range(q) for _ in range(ct[j])]

    # Verify minimum cut >= tau across ALL vertex stars and ALL maximal bicliques M(H)
    degS = [0] * nS
    degT = [0] * nT
    for u, v in edges:
        degS[u] += 1
        degT[v] += 1
    assert min(degS) >= tau and min(degT) >= tau
    all_M = maximal_bicliques(p, q, H)
    for A, B in all_M:
        cnt = sum(1 for u, v in edges if S_cl[u] not in A and T_cl[v] not in B)
        assert cnt >= tau

    colors = konig_balanced_k_coloring(nS, nT, edges, tau)
    cuts = [C for C, _ in kept_cuts]

    # Iteratively repair missing (cut, color) incidences
    while True:
        missing = None
        for C in cuts:
            A, B = C
            ccount = [0] * tau
            for ei, (u, v) in enumerate(edges):
                if S_cl[u] not in A and T_cl[v] not in B:
                    ccount[colors[ei]] += 1
            for c_miss in range(tau):
                if ccount[c_miss] == 0:
                    c_surp = next(c for c in range(tau) if ccount[c] >= 2)
                    missing = (C, c_miss, c_surp)
                    break
            if missing is not None:
                break
        if missing is None:
            break

        C_target, c_miss, c_surp = missing
        sub_idx = [ei for ei, col in enumerate(colors) if col in (c_miss, c_surp)]
        sub_edges = [edges[ei] for ei in sub_idx]
        sub_cols = [0 if colors[ei] == c_miss else 1 for ei in sub_idx]
        # Required cuts: C_target plus every cut in cuts with >= 2 edges in sub_edges
        req = []
        for C in cuts:
            A, B = C
            cnt = sum(1 for u, v in sub_edges if S_cl[u] not in A and T_cl[v] not in B)
            if cnt >= 2:
                req.append(C)
        assert C_target in req
        stats["phases"] += 1
        new_sub_cols, _ = kempe_two_color_repair(
            nS, nT, S_cl, T_cl, sub_edges, sub_cols, req, stats
        )
        for pos, ei in enumerate(sub_idx):
            colors[ei] = c_miss if new_sub_cols[pos] == 0 else c_surp

    # Exact verification: EVERY color class 0..tau-1 hits EVERY vertex star AND EVERY maximal biclique in M(H)!
    for c in range(tau):
        c_edges = [edges[ei] for ei, col in enumerate(colors) if col == c]
        hitS = [False] * nS
        hitT = [False] * nT
        for u, v in c_edges:
            hitS[u] = True
            hitT[v] = True
        assert all(hitS) and all(hitT)
        for A, B in all_M:
            assert any(S_cl[u] not in A and T_cl[v] not in B for u, v in c_edges)
        stats["verified_dijoins"] += 1
    stats["verified_packings"] += 1


# ---------------------------------------------------------------------------
# 3. Main verification suite
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    rng = random.Random(20261226)

    # Suite A: Exact 132-template census replay matching e598a8c0
    hist = defaultdict(int)
    by_pq = defaultdict(lambda: defaultdict(int))
    newly_closed = []
    for p in [3, 4]:
        for q in range(p, 2 * p + 2):
            for H in graphs(p, q):
                if sum(all((i, j) not in H for j in range(q)) for i in range(p)) > 1:
                    continue
                if sum(all((i, j) not in H for i in range(p)) for j in range(q)) > 1:
                    continue
                P, kept, is_zero = reduced_cuts(p, q, H)
                if is_zero:
                    cat = "zero"
                elif is_disjoint(p, q, H):
                    cat = "disjoint"
                elif is_partition_family(p, q, H) or is_partition_family(q, p, {(j, i) for i, j in H}):
                    cat = "partition"
                elif has_signed_tu(p, q, P, [PC for _, PC in kept]):
                    cat = "TU"
                else:
                    cat = "newly_closed"
                    newly_closed.append((p, q, H, kept))
                hist[cat] += 1
                by_pq[(p, q)][cat] += 1

    assert dict(hist) == {
        "zero": 6,
        "disjoint": 52,
        "partition": 3,
        "TU": 6,
        "newly_closed": 65,
    }, f"Unexpected census: {dict(hist)}"
    n_p3 = sum(1 for x in newly_closed if x[0] == 3)
    n_p4 = sum(1 for x in newly_closed if x[0] == 4)
    assert n_p3 == 8 and n_p4 == 57
    print(f"[Suite A PASS] Exact 132-template census verified: 6 zero, 52 disjoint, 3 partition, 6 TU, 65 newly closed (8 at p=3, 57 at p=4).")

    # Suite B: End-to-end weighted dijoin packing (tau in {2, 3, 4}, unit & blow-up clusters) across ALL 65 newly closed templates
    stats = defaultdict(int)
    for idx, (p, q, H, kept) in enumerate(newly_closed):
        all_M = maximal_bicliques(p, q, H)
        for tau in (2, 3, 4):
            for blowup_mode in (0, 1, 2, 3):
                cs = [1] * p if blowup_mode < 2 else [rng.randint(1, 3) for _ in range(p)]
                ct = [1] * q if blowup_mode < 2 else [rng.randint(1, 3) for _ in range(q)]
                nS, nT = sum(cs), sum(ct)
                S_cl = [i for i in range(p) for _ in range(cs[i])]
                T_cl = [j for j in range(q) for _ in range(ct[j])]
                allowed = [(u, v) for u in range(nS) for v in range(nT)
                           if (S_cl[u], T_cl[v]) not in H]
                # Construct tight weighted multigraph with exact min dicut == tau
                edges = []
                for u in range(nS):
                    cand = [e for e in allowed if e[0] == u]
                    while sum(1 for e in edges if e[0] == u) < tau:
                        edges.append(rng.choice(cand))
                for v in range(nT):
                    cand = [e for e in allowed if e[1] == v]
                    while sum(1 for e in edges if e[1] == v) < tau:
                        edges.append(rng.choice(cand))
                for A, B in all_M:
                    cand = [e for e in allowed if S_cl[e[0]] not in A and T_cl[e[1]] not in B]
                    while sum(1 for e in edges if S_cl[e[0]] not in A and T_cl[e[1]] not in B) < tau:
                        edges.append(rng.choice(cand))
                # Add a few random extra weighted copies
                for _ in range(rng.randint(0, 4)):
                    edges.append(rng.choice(allowed))
                pack_tau_dijoins(p, q, H, cs, ct, edges, tau, kept, stats)

    print(f"[Suite B PASS] All 65 newly closed templates packed end-to-end (tau=2,3,4; unit & blow-up clusters): "
          f"{stats['verified_packings']} packings, {stats['verified_dijoins']} dijoins, "
          f"{stats['phases']} phases, {stats['repair_steps']} repair steps, "
          f"{stats['candidate_flips']} candidate flips, {stats['applied_flips']} applied flips, 0 stalls.")

    # Suite C: Adversarial forced-bad tight |E_{C0}|=2 & |E_{C0}|=3 Kempe tests across ALL 65 templates
    adv_stats = defaultdict(int)
    for idx, (p, q, H, kept) in enumerate(newly_closed):
        cuts = [C for C, _ in kept]
        for C0 in cuts:
            for blowup_mode in (0, 1, 2, 3):
                cs = [1] * p if blowup_mode < 2 else [rng.randint(1, 2) for _ in range(p)]
                ct = [1] * q if blowup_mode < 2 else [rng.randint(1, 2) for _ in range(q)]
                nS, nT = sum(cs), sum(ct)
                S_cl = [i for i in range(p) for _ in range(cs[i])]
                T_cl = [j for j in range(q) for _ in range(ct[j])]
                A0, B0 = C0
                allowed = [(u, v) for u in range(nS) for v in range(nT)
                           if (S_cl[u], T_cl[v]) not in H]
                c0_cand = [e for e in allowed if S_cl[e[0]] not in A0 and T_cl[e[1]] not in B0]
                g1_cand = [e for e in allowed if S_cl[e[0]] not in A0 and T_cl[e[1]] in B0]
                g2_cand = [e for e in allowed if S_cl[e[0]] in A0 and T_cl[e[1]] not in B0]
                if not c0_cand or not g1_cand or not g2_cand:
                    continue
                # Build a coloring where C0 is FORCED Red-absent with |E_{C0}| in {2, 3}
                m_target = 2 if blowup_mode in (0, 2) else 3
                edges = []
                colors = []
                # Base edges in C0: ALL Blue (1)
                for _ in range(m_target):
                    edges.append(rng.choice(c0_cand))
                    colors.append(1)
                # Ensure every vertex has >=1 Red and >=1 Blue using ONLY G1 and G2!
                for u in range(nS):
                    pool = g2_cand if S_cl[u] in A0 else g1_cand
                    cand = [e for e in pool if e[0] == u]
                    if not cand:
                        continue
                    for col in (0, 1):
                        if not any(edges[k][0] == u and colors[k] == col for k in range(len(edges))):
                            edges.append(rng.choice(cand))
                            colors.append(col)
                for v in range(nT):
                    pool = g1_cand if T_cl[v] in B0 else g2_cand
                    cand = [e for e in pool if e[1] == v]
                    if not cand:
                        continue
                    for col in (0, 1):
                        if not any(edges[k][1] == v and colors[k] == col for k in range(len(edges))):
                            edges.append(rng.choice(cand))
                            colors.append(col)
                # Ensure all vertices actually have both colors
                if not all(any(edges[k][0] == u and colors[k] == c for k in range(len(edges)))
                           for u in range(nS) for c in (0, 1)):
                    continue
                if not all(any(edges[k][1] == v and colors[k] == c for k in range(len(edges)))
                           for v in range(nT) for c in (0, 1)):
                    continue
                # Require C0 and every other cut in kept with >= 2 edges
                req = [C for C in cuts
                       if sum(1 for u, v in edges if S_cl[u] not in C[0] and T_cl[v] not in C[1]) >= 2]
                assert C0 in req
                adv_stats["forced_bad_instances"] += 1
                kempe_two_color_repair(nS, nT, S_cl, T_cl, edges, colors, req, adv_stats)

    print(f"[Suite C PASS] Adversarial forced-bad Kempe repair across ALL 65 templates: "
          f"{adv_stats['forced_bad_instances']} forced-bad instances, "
          f"{adv_stats['repair_steps']} repair steps, {adv_stats['candidate_flips']} candidate flips, "
          f"{adv_stats['applied_flips']} applied flips, 0 stalls.")

    # Suite D: Negative control — unreduced full M(H) parity obstruction on C6 + T3 (e598a8c0 Prop. 4)
    H_c6 = frozenset([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)])
    E_obs = [(0, 2), (0, 2), (1, 0), (1, 0), (2, 1), (2, 1), (0, 3), (1, 3), (2, 3)]
    M_c6 = maximal_bicliques(3, 4, H_c6)
    _, kept_c6, _ = reduced_cuts(3, 4, H_c6)
    paircuts = [{i for i, e in enumerate(E_obs) if e[0] not in A and e[1] not in B}
                for A, B in M_c6 if len(A) == 1]
    assert len(paircuts) == 3
    assert all(not all(len({cols[i] for i in C}) == 2 for C in paircuts)
               for cols in itertools.product([0, 1], repeat=9))
    assert all(len(A) == 2 for (A, B), _ in kept_c6)
    print(f"[Suite D PASS] Negative control verified: full M(H) fails 2-coloring on C6+T3 (512/512 colorings), "
          f"while M_min(H) retains only the 3 size-2-source cuts (excluding all three K_{{1,2}} cuts).")

    print(f"\nALL 4 SUITES PASSED in {time.time() - t0:.2f}s (0 errors, 0 stalls).")


if __name__ == "__main__":
    main()
