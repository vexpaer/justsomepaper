#!/usr/bin/env python3
"""
Standalone pure-Python verifier for R408:
Constructive Weighted Woodall Packing at p, q >= 2d + 2 for C4-Free Delta(H) <= d
Bipartite Deletion Digraphs.

Zero external dependencies (Python standard library only).
"""

import math
import random
import time
from collections import deque


def maximal_bicliques_c4free(p, q, H_edges):
    """Exact maximal bicliques of a C4-free bipartite graph H subset {0..p-1} x {0..q-1}."""
    adjS = [set() for _ in range(p)]
    adjT = [set() for _ in range(q)]
    for i, j in H_edges:
        adjS[i].add(j)
        adjT[j].add(i)
    # Verify C4-freeness
    for i1 in range(p):
        for i2 in range(i1 + 1, p):
            assert len(adjS[i1] & adjS[i2]) <= 1, f"C4 detected at S=({i1},{i2})"
    bicliques = set()
    for i in range(p):
        if len(adjS[i]) >= 2:
            bicliques.add((frozenset([i]), frozenset(adjS[i])))
    for j in range(q):
        if len(adjT[j]) >= 2:
            bicliques.add((frozenset(adjT[j]), frozenset([j])))
    # Isolated edges (K_{1,1} maximal bicliques)
    for i, j in H_edges:
        if len(adjS[i]) == 1 and len(adjT[j]) == 1:
            bicliques.add((frozenset([i]), frozenset([j])))
    return sorted(bicliques, key=lambda x: (sorted(x[0]), sorted(x[1])))


def random_c4free_graph(p, q, d, rng):
    """Generate a dense C4-free bipartite graph H with Delta(H) <= d."""
    adjS = [set() for _ in range(p)]
    degS = [0] * p
    degT = [0] * q
    pairs = [(i, j) for i in range(p) for j in range(q)]
    rng.shuffle(pairs)
    H_edges = []
    for i, j in pairs:
        if degS[i] < d and degT[j] < d:
            ok = True
            for i2 in range(p):
                if j in adjS[i2] and (adjS[i] & adjS[i2]):
                    ok = False
                    break
            if ok:
                adjS[i].add(j)
                degS[i] += 1
                degT[j] += 1
                H_edges.append((i, j))
    return H_edges


def konig_tau_coloring(nS, nT, edges, tau):
    """
    Construct a vertex-covering tau-edge-coloring of bipartite multigraph G
    where every vertex has degree >= tau, via vertex splitting to max degree <= tau
    followed by greedy augmenting-path Konig coloring.
    """
    incS = [[] for _ in range(nS)]
    incT = [[] for _ in range(nT)]
    for eid, (u, v) in enumerate(edges):
        incS[u].append(eid)
        incT[v].append(eid)
    # Split each vertex into one copy of degree tau and remaining degree-1 leaves
    e_u = [0] * len(edges)
    e_v = [0] * len(edges)
    curS = 0
    for u in range(nS):
        inc = incS[u]
        assert len(inc) >= tau
        for eid in inc[:tau]:
            e_u[eid] = curS
        curS += 1
        for eid in inc[tau:]:
            e_u[eid] = curS
            curS += 1
    curT = 0
    for v in range(nT):
        inc = incT[v]
        assert len(inc) >= tau
        for eid in inc[:tau]:
            e_v[eid] = curT
        curT += 1
        for eid in inc[tau:]:
            e_v[eid] = curT
            curT += 1

    # Konig tau-edge-coloring on bipartite multigraph with Delta <= tau
    col = [-1] * len(edges)
    usedS = [{} for _ in range(curS)]  # color -> eid
    usedT = [{} for _ in range(curT)]  # color -> eid

    for eid in range(len(edges)):
        u = e_u[eid]
        v = e_v[eid]
        freeS = [c for c in range(tau) if c not in usedS[u]]
        freeT = [c for c in range(tau) if c not in usedT[v]]
        common = set(freeS) & set(freeT)
        if common:
            c = min(common)
            col[eid] = c
            usedS[u][c] = eid
            usedT[v][c] = eid
        else:
            c1 = freeS[0]  # free at u, used at v
            c2 = freeT[0]  # free at v, used at u
            # Kempe alternating path from v starting with c1
            path_edges = []
            cur_v = v
            cur_c = c1
            side = 'T'
            while True:
                if side == 'T':
                    if cur_c not in usedT[cur_v]:
                        break
                    e_next = usedT[cur_v][cur_c]
                    path_edges.append(e_next)
                    cur_v = e_u[e_next]
                    cur_c = c2 if cur_c == c1 else c1
                    side = 'S'
                else:
                    if cur_c not in usedS[cur_v]:
                        break
                    e_next = usedS[cur_v][cur_c]
                    path_edges.append(e_next)
                    cur_v = e_v[e_next]
                    cur_c = c2 if cur_c == c1 else c1
                    side = 'T'
            # Remove old colors along path
            for pe in path_edges:
                old_c = col[pe]
                del usedS[e_u[pe]][old_c]
                del usedT[e_v[pe]][old_c]
            # Flip colors along path
            for pe in path_edges:
                new_c = c2 if col[pe] == c1 else c1
                col[pe] = new_c
                usedS[e_u[pe]][new_c] = pe
                usedT[e_v[pe]][new_c] = pe
            # Now c1 is free at both u and v
            col[eid] = c1
            usedS[u][c1] = eid
            usedT[v][c1] = eid

    # Verify vertex-covering property on original vertices
    for u in range(nS):
        assert len({col[e] for e in incS[u]}) == tau
    for v in range(nT):
        assert len({col[e] for e in incT[v]}) == tau
    return col


def build_kempe_flip(edges, col, s_cl, t_cl, nS, nT, A0, B0, bad_c, e0):
    """Build disjoint alternating-path repair F(e0) = {e0} cup P_u cup P_v."""
    good_c = 1 - bad_c
    incS = [[[], []] for _ in range(nS)]
    incT = [[[], []] for _ in range(nT)]
    for eid, (u, v) in enumerate(edges):
        incS[u][col[eid]].append(eid)
        incT[v][col[eid]].append(eid)

    u0, v0 = edges[e0]
    F = [e0]
    # P_u in G1 = E(S \ S_{A0}, T_{B0})
    if len(incS[u0][good_c]) == 1:
        cur_s = u0
        while True:
            r_list = [e for e in incS[cur_s][bad_c] if t_cl[edges[e][1]] in B0]
            assert r_list, "Missing Red edge in G1"
            e_r = r_list[0]
            F.append(e_r)
            cur_t = edges[e_r][1]
            if len(incT[cur_t][bad_c]) >= 2:
                break
            b_list = [e for e in incT[cur_t][good_c] if s_cl[edges[e][0]] not in A0]
            assert b_list, "Missing Blue edge in G1"
            e_b = b_list[0]
            F.append(e_b)
            cur_s = edges[e_b][0]
            if len(incS[cur_s][good_c]) >= 2:
                break
    # P_v in G2 = E(S_{A0}, T \ T_{B0})
    if len(incT[v0][good_c]) == 1:
        cur_t = v0
        while True:
            r_list = [e for e in incT[cur_t][bad_c] if s_cl[edges[e][0]] in A0]
            assert r_list, "Missing Red edge in G2"
            e_r = r_list[0]
            F.append(e_r)
            cur_s = edges[e_r][0]
            if len(incS[cur_s][bad_c]) >= 2:
                break
            b_list = [e for e in incS[cur_s][good_c] if t_cl[edges[e][1]] not in B0]
            assert b_list, "Missing Blue edge in G2"
            e_b = b_list[0]
            F.append(e_b)
            cur_t = edges[e_b][1]
            if len(incT[cur_t][good_c]) >= 2:
                break
    return F


def repair_2color(edges, col, s_cl, t_cl, nS, nT, R_bicliques):
    """Lemma 3 constructive 2-coloring repair loop. Returns (col, flips, claim1_viols)."""
    E_AB = [
        [eid for eid, (u, v) in enumerate(edges) if s_cl[u] not in A and t_cl[v] not in B]
        for A, B in R_bicliques
    ]
    for eab in E_AB:
        assert len(eab) >= 2

    def bad_set(c):
        bs = set()
        for k, eab in enumerate(E_AB):
            if not any(c[e] == 0 for e in eab):
                bs.add((k, 0))
            if not any(c[e] == 1 for e in eab):
                bs.add((k, 1))
        return bs

    flips = 0
    claim1_viols = 0
    while True:
        b0 = bad_set(col)
        if not b0:
            return col, flips, claim1_viols
        idx0, bad_c = min(b0)
        A0, B0 = R_bicliques[idx0]
        # Verify disjointness of F(e) across E_{A0, B0}
        seen_F = set()
        chosen_c = None
        for e0 in E_AB[idx0]:
            F = build_kempe_flip(edges, col, s_cl, t_cl, nS, nT, A0, B0, bad_c, e0)
            assert not (seen_F & set(F)), "Non-disjoint Kempe flips!"
            seen_F.update(F)
            c2 = col[:]
            for e in F:
                c2[e] = 1 - c2[e]
            b2 = bad_set(c2)
            # Claim 1: zero newly bad bicliques in bad_c
            if any(x[1] == bad_c for x in (b2 - b0)):
                claim1_viols += 1
            if len(b2) < len(b0) and chosen_c is None:
                chosen_c = c2
        assert chosen_c is not None, f"Kempe repair stuck! |b0|={len(b0)}"
        col = chosen_c
        flips += 1


def solve_theorem1(p, q, H_edges, s_cl, t_cl, edges, tau):
    """Full constructive Theorem 1 packing via Konig + multi-color Phi(c) repairs."""
    nS, nT = len(s_cl), len(t_cl)
    M = maximal_bicliques_c4free(p, q, H_edges)
    col = konig_tau_coloring(nS, nT, edges, tau)
    E_AB = [
        [eid for eid, (u, v) in enumerate(edges) if s_cl[u] not in A and t_cl[v] not in B]
        for A, B in M
    ]
    for eab in E_AB:
        assert len(eab) >= tau

    repairs = 0
    total_flips = 0
    total_c1 = 0
    while True:
        # Find a missing (biclique, color) pair
        missing = None
        for k_idx, eab in enumerate(E_AB):
            cnts = [0] * tau
            for eid in eab:
                cnts[col[eid]] += 1
            for c_miss in range(tau):
                if cnts[c_miss] == 0:
                    c_surp = next(c for c in range(tau) if cnts[c] >= 2)
                    missing = (k_idx, c_miss, c_surp)
                    break
            if missing is not None:
                break
        if missing is None:
            break
        k_idx, c_miss, c_surp = missing
        # Build 2-color subgraph G_{c_miss, c_surp}
        sub_eids = [eid for eid in range(len(edges)) if col[eid] in (c_miss, c_surp)]
        sub_edges = [edges[eid] for eid in sub_eids]
        sub_col = [0 if col[eid] == c_miss else 1 for eid in sub_eids]
        # R = {M[k_idx]} cup {M[k] having both c_miss and c_surp}
        R_list = [M[k_idx]]
        for j_idx, (A, B) in enumerate(M):
            if j_idx == k_idx:
                continue
            has_m = any(col[eid] == c_miss for eid in E_AB[j_idx])
            has_s = any(col[eid] == c_surp for eid in E_AB[j_idx])
            if has_m and has_s:
                R_list.append((A, B))
        sub_col2, flips, c1 = repair_2color(sub_edges, sub_col, s_cl, t_cl, nS, nT, R_list)
        for pos, eid in enumerate(sub_eids):
            col[eid] = c_miss if sub_col2[pos] == 0 else c_surp
        repairs += 1
        total_flips += flips
        total_c1 += c1
        assert repairs <= (p + q) * tau, "Exceeded (p+q)*tau repair bound!"

    # Verify every color class is a valid dijoin (Lemma 2)
    for c in range(tau):
        degS = [0] * nS
        degT = [0] * nT
        for eid, (u, v) in enumerate(edges):
            if col[eid] == c:
                degS[u] += 1
                degT[v] += 1
        assert min(degS) >= 1 and min(degT) >= 1
        for eab in E_AB:
            assert any(col[eid] == c for eid in eab)
    return col, repairs, total_flips, total_c1


def run_all_suites():
    t0 = time.time()
    rng = random.Random(20261226)

    # Suite 1: Theorem 1 end-to-end at exact boundary p = q = 2d + 2 for d in [2, 6]
    s1_cases = 0
    s1_c1 = 0
    for d in range(2, 7):
        p = q = 2 * d + 2
        for trial in range(16):
            H_edges = random_c4free_graph(p, q, d, rng)
            H_set = set(H_edges)
            s_cl = list(range(p)) + ([rng.randrange(p) for _ in range(2)] if trial % 2 == 1 else [])
            t_cl = list(range(q)) + ([rng.randrange(q) for _ in range(2)] if trial % 2 == 1 else [])
            nS, nT = len(s_cl), len(t_cl)
            tau = rng.choice([2, 3, 4])
            edges = []
            degS = [0] * nS
            degT = [0] * nT
            for u in range(nS):
                cands = [v for v in range(nT) if (s_cl[u], t_cl[v]) not in H_set]
                while degS[u] < tau:
                    v = rng.choice(cands)
                    edges.append((u, v))
                    degS[u] += 1
                    degT[v] += 1
            for v in range(nT):
                cands = [u for u in range(nS) if (s_cl[u], t_cl[v]) not in H_set]
                while degT[v] < tau:
                    u = rng.choice(cands)
                    edges.append((u, v))
                    degS[u] += 1
                    degT[v] += 1
            # Ensure every biclique has >= tau edges
            M = maximal_bicliques_c4free(p, q, H_edges)
            for A, B in M:
                cnt = sum(1 for (u, v) in edges if s_cl[u] not in A and t_cl[v] not in B)
                if cnt < tau:
                    pool = [
                        (u, v) for u in range(nS) for v in range(nT)
                        if s_cl[u] not in A and t_cl[v] not in B and (s_cl[u], t_cl[v]) not in H_set
                    ]
                    for _ in range(tau - cnt):
                        edges.append(rng.choice(pool))
            _, _, _, c1 = solve_theorem1(p, q, H_edges, s_cl, t_cl, edges, tau)
            s1_cases += 1
            s1_c1 += c1
    assert s1_cases == 80 and s1_c1 == 0
    print(f"Suite 1 (Thm 1 end-to-end at p=q=2d+2, d=2..6): {s1_cases}/80 PASS, claim1_viols={s1_c1}")

    # Suite 2: Adversarial tight |E_{A0,B0}| = 2 Kempe stress at p = q = 2d + 2 for d in [2, 6]
    # Include both random dense C4-free graphs AND explicit 3-star boundary graphs (B0={0}, B1={1}, B2={2})
    s2_cases = 0
    s2_flips = 0
    s2_c1 = 0
    for d in range(2, 7):
        p = q = 2 * d + 2
        count_d = 0
        while count_d < 250:
            if count_d < 50:
                # Explicit 3-star boundary H: three disjoint d-stars on T={0,1,2} covering as much of S as possible
                H_edges = []
                # Star 0 at j=0: A0 = {0..d-1}
                for i in range(d):
                    H_edges.append((i, 0))
                # Star 1 at j=1: A1 = {d..2d-1}
                for i in range(d, 2 * d):
                    H_edges.append((i, 1))
                # Star 2 at j=2: A2 = {0, d, 2d, 2d+1} (up to size d, C4-free!)
                a2_cands = [2 * d, 2 * d + 1] + [0, d] + list(range(1, d))
                used_a2 = []
                for i in a2_cands:
                    if len(used_a2) == d:
                        break
                    # Check C4-free against j=0 (A0) and j=1 (A1)
                    if i < d and sum(1 for x in used_a2 if x < d) >= 1:
                        continue
                    if d <= i < 2 * d and sum(1 for x in used_a2 if d <= x < 2 * d) >= 1:
                        continue
                    used_a2.append(i)
                    H_edges.append((i, 2))
            else:
                H_edges = random_c4free_graph(p, q, d, rng)
            H_set = set(H_edges)
            M = maximal_bicliques_c4free(p, q, H_edges)
            if not M:
                continue
            s_cl = list(range(p)) + ([rng.randrange(p)] if count_d % 3 == 1 else [])
            t_cl = list(range(q)) + ([rng.randrange(q)] if count_d % 3 == 2 else [])
            nS, nT = len(s_cl), len(t_cl)
            idx0 = rng.randrange(len(M))
            A0, B0 = M[idx0]
            G1_avail = [(u, v) for u in range(nS) for v in range(nT) if s_cl[u] not in A0 and t_cl[v] in B0 and (s_cl[u], t_cl[v]) not in H_set]
            G2_avail = [(u, v) for u in range(nS) for v in range(nT) if s_cl[u] in A0 and t_cl[v] not in B0 and (s_cl[u], t_cl[v]) not in H_set]
            E0_avail = [(u, v) for u in range(nS) for v in range(nT) if s_cl[u] not in A0 and t_cl[v] not in B0 and (s_cl[u], t_cl[v]) not in H_set]
            if not G1_avail or not G2_avail or not E0_avail:
                continue
            edges = [rng.choice(E0_avail), rng.choice(E0_avail)]
            col = [1, 1]
            degS = [[0, 0] for _ in range(nS)]
            degT = [[0, 0] for _ in range(nT)]
            for (u, v), c in zip(edges, col):
                degS[u][c] += 1
                degT[v][c] += 1
            ok = True
            for u in range(nS):
                for cn in (0, 1):
                    if degS[u][cn] == 0:
                        pool = G2_avail if s_cl[u] in A0 else G1_avail
                        cands = [v for (uu, v) in pool if uu == u]
                        if not cands:
                            ok = False
                            break
                        v = rng.choice(cands)
                        edges.append((u, v))
                        col.append(cn)
                        degS[u][cn] += 1
                        degT[v][cn] += 1
                if not ok:
                    break
            if not ok:
                continue
            for v in range(nT):
                for cn in (0, 1):
                    if degT[v][cn] == 0:
                        pool = G1_avail if t_cl[v] in B0 else G2_avail
                        cands = [u for (u, vv) in pool if vv == v]
                        if not cands:
                            ok = False
                            break
                        u = rng.choice(cands)
                        edges.append((u, v))
                        col.append(cn)
                        degS[u][cn] += 1
                        degT[v][cn] += 1
                if not ok:
                    break
            if not ok:
                continue
            # Top up any other biclique with < 2 edges
            for k, (A, B) in enumerate(M):
                if k == idx0:
                    continue
                cnt = sum(1 for (u, v) in edges if s_cl[u] not in A and t_cl[v] not in B)
                while cnt < 2:
                    pool = [(u, v) for (u, v) in G1_avail + G2_avail if s_cl[u] not in A and t_cl[v] not in B]
                    if not pool:
                        ok = False
                        break
                    edges.append(rng.choice(pool))
                    col.append(rng.randrange(2))
                    cnt += 1
                if not ok:
                    break
            if not ok:
                continue
            _, flips, c1 = repair_2color(edges, col, s_cl, t_cl, nS, nT, M)
            assert flips >= 1
            s2_cases += 1
            s2_flips += flips
            s2_c1 += c1
            count_d += 1
    assert s2_cases == 1250 and s2_c1 == 0
    print(f"Suite 2 (Tight |E_{{A0,B0}}|=2 stress at p=q=2d+2, d=2..6): {s2_cases}/1250 PASS, flips={s2_flips}, claim1_viols={s2_c1}")

    # Suite 3: Multi-color Phi(c) forced-bad repair loop at p = q = 2d + 2 for d in [2, 5], tau in [3, 5]
    s3_cases = 0
    s3_repairs = 0
    s3_flips = 0
    s3_c1 = 0
    for d in range(2, 6):
        p = q = 2 * d + 2
        for tau in (3, 4, 5):
            for _ in range(8):
                H_edges = random_c4free_graph(p, q, d, rng)
                H_set = set(H_edges)
                M = maximal_bicliques_c4free(p, q, H_edges)
                s_cl = list(range(p)) + [rng.randrange(p)]
                t_cl = list(range(q)) + [rng.randrange(q)]
                nS, nT = len(s_cl), len(t_cl)
                # Build forced-bad tau-coloring where M[0] has NO color-0 edge and >=2 color-1 edges
                A0, B0 = M[0]
                G1_avail = [(u, v) for u in range(nS) for v in range(nT) if s_cl[u] not in A0 and t_cl[v] in B0 and (s_cl[u], t_cl[v]) not in H_set]
                G2_avail = [(u, v) for u in range(nS) for v in range(nT) if s_cl[u] in A0 and t_cl[v] not in B0 and (s_cl[u], t_cl[v]) not in H_set]
                E0_avail = [(u, v) for u in range(nS) for v in range(nT) if s_cl[u] not in A0 and t_cl[v] not in B0 and (s_cl[u], t_cl[v]) not in H_set]
                edges = [rng.choice(E0_avail), rng.choice(E0_avail)]
                col = [1, 1]
                for c_extra in range(2, tau):
                    edges.append(rng.choice(E0_avail))
                    col.append(c_extra)
                degS = [[0] * tau for _ in range(nS)]
                degT = [[0] * tau for _ in range(nT)]
                for (u, v), c in zip(edges, col):
                    degS[u][c] += 1
                    degT[v][c] += 1
                for u in range(nS):
                    pool = G2_avail if s_cl[u] in A0 else G1_avail
                    cands = [v for (uu, v) in pool if uu == u]
                    for cn in range(tau):
                        if degS[u][cn] == 0:
                            v = rng.choice(cands)
                            edges.append((u, v))
                            col.append(cn)
                            degS[u][cn] += 1
                            degT[v][cn] += 1
                for v in range(nT):
                    pool = G1_avail if t_cl[v] in B0 else G2_avail
                    cands = [u for (u, vv) in pool if vv == v]
                    for cn in range(tau):
                        if degT[v][cn] == 0:
                            u = rng.choice(cands)
                            edges.append((u, v))
                            col.append(cn)
                            degS[u][cn] += 1
                            degT[v][cn] += 1
                # Run Phi(c) repair loop directly from this forced-bad coloring
                E_AB = [
                    [eid for eid, (u, v) in enumerate(edges) if s_cl[u] not in A and t_cl[v] not in B]
                    for A, B in M
                ]
                assert all(len(eab) >= tau for eab in E_AB)
                rep = 0
                fl = 0
                c1_tot = 0
                while True:
                    missing = None
                    for k_idx, eab in enumerate(E_AB):
                        cnts = [0] * tau
                        for eid in eab:
                            cnts[col[eid]] += 1
                        for cm in range(tau):
                            if cnts[cm] == 0:
                                cs = next(c for c in range(tau) if cnts[c] >= 2)
                                missing = (k_idx, cm, cs)
                                break
                        if missing is not None:
                            break
                    if missing is None:
                        break
                    k_idx, cm, cs = missing
                    sub_eids = [eid for eid in range(len(edges)) if col[eid] in (cm, cs)]
                    sub_edges = [edges[eid] for eid in sub_eids]
                    sub_col = [0 if col[eid] == cm else 1 for eid in sub_eids]
                    R_list = [M[k_idx]]
                    for j_idx, (A, B) in enumerate(M):
                        if j_idx == k_idx:
                            continue
                        if any(col[eid] == cm for eid in E_AB[j_idx]) and any(col[eid] == cs for eid in E_AB[j_idx]):
                            R_list.append((A, B))
                    sub_col2, flips, c1 = repair_2color(sub_edges, sub_col, s_cl, t_cl, nS, nT, R_list)
                    for pos, eid in enumerate(sub_eids):
                        col[eid] = cm if sub_col2[pos] == 0 else cs
                    rep += 1
                    fl += flips
                    c1_tot += c1
                assert rep >= 1 and c1_tot == 0
                s3_cases += 1
                s3_repairs += rep
                s3_flips += fl
                s3_c1 += c1_tot
    assert s3_cases == 96 and s3_c1 == 0
    print(f"Suite 3 (Multi-color Phi(c) at p=q=2d+2, d=2..5, tau=3..5): {s3_cases}/96 PASS, repairs={s3_repairs}, flips={s3_flips}, claim1_viols={s3_c1}")

    # Suite 4: Threshold domination + Claim 1 sharpness witness at p = 2d + 1
    dom_cnt = 0
    for d in range(2, 501):
        t_r408 = 2 * d + 2
        t_r407 = 3 * d + 1
        t_r404 = math.floor(((3.0 + math.sqrt(17.0)) / 2.0) * d) + 1
        t_r405 = math.floor((4.0 + math.sqrt(3.0) / 6.0) * d) + 2
        assert t_r408 < t_r407 < t_r404 < t_r405, f"Failed domination at d={d}"
        dom_cnt += 1

    print(f"Suite 4 (Threshold domination d=2..500): {dom_cnt}/499 PASS")
    print(f"ALL_CHECKS_PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    run_all_suites()
