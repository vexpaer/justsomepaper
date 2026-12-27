#!/usr/bin/env python3
"""Independent pure-Python verifier for R406:
Constructive Weighted Woodall Packing for Unrestricted Delta(H) <= 2 (p, q >= 7)
and Universal min(p, q) <= 2 Reduction.

Zero external dependencies (Python standard library only).
"""

import random
import time


def maximal_bicliques_delta2(p, q, H_edges):
    """Return all maximal bicliques (A, B) of H with A subset [p], B subset [q]."""
    adj_s = [set() for _ in range(p)]
    for i, j in H_edges:
        adj_s[i].add(j)
    bics = set()
    for i in range(p):
        if adj_s[i]:
            B = tuple(sorted(adj_s[i]))
            A = tuple(u for u in range(p) if adj_s[i].issubset(adj_s[u]))
            bics.add((A, B))
    adj_t = [set() for _ in range(q)]
    for i, j in H_edges:
        adj_t[j].add(i)
    for j in range(q):
        if adj_t[j]:
            A = tuple(sorted(adj_t[j]))
            B = tuple(v for v in range(q) if adj_t[j].issubset(adj_t[v]))
            bics.add((A, B))
    return sorted(bics)


def konig_tau_coloring(nS, nT, edges, tau):
    """Construct a tau-edge-coloring where every vertex sees all tau colors."""
    curS = [0] * nS
    curT = [0] * nT
    left_id = {}
    right_id = {}
    L_cnt = 0
    R_cnt = 0
    split_edges = []

    for u, v in edges:
        cu = curS[u]
        curS[u] += 1
        cv = curT[v]
        curT[v] += 1
        ku = (u, 0 if cu < tau else cu)
        kv = (v, 0 if cv < tau else cv)
        if ku not in left_id:
            left_id[ku] = L_cnt
            L_cnt += 1
        if kv not in right_id:
            right_id[kv] = R_cnt
            R_cnt += 1
        split_edges.append((left_id[ku], right_id[kv]))

    color = [-1] * len(split_edges)
    adj_L = [[None] * tau for _ in range(L_cnt)]
    adj_R = [[None] * tau for _ in range(R_cnt)]

    for eidx, (u, v) in enumerate(split_edges):
        free_u = [c for c in range(tau) if adj_L[u][c] is None]
        free_v = [c for c in range(tau) if adj_R[v][c] is None]
        common = set(free_u) & set(free_v)
        if common:
            c = min(common)
            color[eidx] = c
            adj_L[u][c] = (v, eidx)
            adj_R[v][c] = (u, eidx)
        else:
            c1 = free_u[0]
            c2 = free_v[0]
            path = []
            curr_side = 'R'
            curr_v = v
            curr_c = c1
            while True:
                if curr_side == 'R':
                    nxt = adj_R[curr_v][curr_c]
                    if nxt is None:
                        break
                    nu, ne = nxt
                    path.append((nu, curr_v, ne, curr_c))
                    curr_side = 'L'
                    curr_v = nu
                    curr_c = c2 if curr_c == c1 else c1
                else:
                    nxt = adj_L[curr_v][curr_c]
                    if nxt is None:
                        break
                    nv, ne = nxt
                    path.append((curr_v, nv, ne, curr_c))
                    curr_side = 'R'
                    curr_v = nv
                    curr_c = c2 if curr_c == c1 else c1
            for pu, pv, pe, pc in path:
                adj_L[pu][pc] = None
                adj_R[pv][pc] = None
            for pu, pv, pe, pc in path:
                nc = c2 if pc == c1 else c1
                color[pe] = nc
                adj_L[pu][nc] = (pv, pe)
                adj_R[pv][nc] = (pu, pe)
            color[eidx] = c1
            adj_L[u][c1] = (v, eidx)
            adj_R[v][c1] = (u, eidx)

    return color


def build_kempe_F(sub_edges, sub_color, nS, nT, bad_col, e_idx):
    """Build the disjoint alternating-path repair F(e) = {e} u P_u u P_v."""
    good_col = 1 - bad_col
    degS = [[0, 0] for _ in range(nS)]
    degT = [[0, 0] for _ in range(nT)]
    incS = [[[], []] for _ in range(nS)]
    incT = [[[], []] for _ in range(nT)]
    for idx, (u, v) in enumerate(sub_edges):
        c = sub_color[idx]
        degS[u][c] += 1
        degT[v][c] += 1
        incS[u][c].append((v, idx))
        incT[v][c].append((u, idx))
    u0, v0 = sub_edges[e_idx]
    F = [e_idx]
    if degS[u0][good_col] == 1:
        s = u0
        while True:
            t, f_idx = incS[s][bad_col][0]
            F.append(f_idx)
            if degT[t][bad_col] >= 2:
                break
            s_next, g_idx = incT[t][good_col][0]
            F.append(g_idx)
            if degS[s_next][good_col] >= 2:
                break
            s = s_next
    if degT[v0][good_col] == 1:
        t = v0
        while True:
            s, f_idx = incT[t][bad_col][0]
            F.append(f_idx)
            if degS[s][bad_col] >= 2:
                break
            t_next, g_idx = incS[s][good_col][0]
            F.append(g_idx)
            if degT[t_next][good_col] >= 2:
                break
            t = t_next
    return F


def bad_pairs_2col(sub_edges, sub_color, s_cl, t_cl, R_bics):
    bads = set()
    for bi, (A_set, B_set) in enumerate(R_bics):
        has0 = False
        has1 = False
        for idx, (u, v) in enumerate(sub_edges):
            if s_cl[u] not in A_set and t_cl[v] not in B_set:
                if sub_color[idx] == 0:
                    has0 = True
                else:
                    has1 = True
                if has0 and has1:
                    break
        if not has0:
            bads.add((bi, 0))
        if not has1:
            bads.add((bi, 1))
    return bads


def repair_2col(sub_edges, sub_color, nS, nT, s_cl, t_cl, R_bics, check_claim1=True):
    """Apply Lemma 2 Kempe repairs until bad(c) = empty."""
    color = sub_color[:]
    flips = 0
    claim1_viols = 0
    bads = bad_pairs_2col(sub_edges, color, s_cl, t_cl, R_bics)
    while bads:
        bi0, bad_col = next(iter(bads))
        A0, B0 = R_bics[bi0]
        E_ab = [idx for idx, (u, v) in enumerate(sub_edges) if s_cl[u] not in A0 and t_cl[v] not in B0]
        assert len(E_ab) >= 2
        best_new_col = None
        best_bads = None
        for e_idx in E_ab:
            F = build_kempe_F(sub_edges, color, nS, nT, bad_col, e_idx)
            nc = color[:]
            for f in F:
                nc[f] ^= 1
            nb = bad_pairs_2col(sub_edges, nc, s_cl, t_cl, R_bics)
            if check_claim1:
                new_same_col = [x for x in (nb - bads) if x[1] == bad_col]
                if new_same_col:
                    claim1_viols += 1
            if len(nb) < len(bads):
                best_new_col = nc
                best_bads = nb
                break
        assert best_new_col is not None, f"Kempe repair stuck with |bads|={len(bads)}"
        color = best_new_col
        bads = best_bads
        flips += 1
    return color, flips, claim1_viols


def run_potential_repair_loop(p, q, H_edges, s_sz, t_sz, edges, init_color, tau, check_claim1=True):
    """Run the Theorem 1 potential-increase loop from any valid vertex-tau-coloring."""
    s_cl = [i for i, sz in enumerate(s_sz) for _ in range(sz)]
    t_cl = [j for j, sz in enumerate(t_sz) for _ in range(sz)]
    nS, nT = len(s_cl), len(t_cl)
    bics = [(set(A), set(B)) for A, B in maximal_bicliques_delta2(p, q, H_edges)]
    bic_edges = [
        [idx for idx, (u, v) in enumerate(edges) if s_cl[u] not in A_set and t_cl[v] not in B_set]
        for A_set, B_set in bics
    ]
    color = init_color[:]
    total_repairs = 0
    total_flips = 0
    claim1_viols = 0

    def phi(col):
        val = 0
        for bi in range(len(bics)):
            val += len({col[idx] for idx in bic_edges[bi]})
        return val

    prev_phi = phi(color)
    while True:
        missing = None
        for bi in range(len(bics)):
            counts = [0] * tau
            for idx in bic_edges[bi]:
                counts[color[idx]] += 1
            for k in range(tau):
                if counts[k] == 0:
                    l = max(range(tau), key=lambda c: counts[c])
                    assert counts[l] >= 2
                    missing = (bi, k, l)
                    break
            if missing is not None:
                break
        if missing is None:
            break
        bi_miss, k, l = missing
        sub_idx = [idx for idx, c in enumerate(color) if c == k or c == l]
        sub_edges = [edges[idx] for idx in sub_idx]
        sub_color = [0 if color[idx] == k else 1 for idx in sub_idx]
        R_bics = []
        for bi in range(len(bics)):
            if bi == bi_miss:
                R_bics.append(bics[bi])
            else:
                has_k = any(color[idx] == k for idx in bic_edges[bi])
                has_l = any(color[idx] == l for idx in bic_edges[bi])
                if has_k and has_l:
                    R_bics.append(bics[bi])
        repaired_sub, flips, c1v = repair_2col(
            sub_edges, sub_color, nS, nT, s_cl, t_cl, R_bics, check_claim1=check_claim1
        )
        for pos, idx in enumerate(sub_idx):
            color[idx] = k if repaired_sub[pos] == 0 else l
        new_phi = phi(color)
        assert new_phi > prev_phi, f"Potential did not strictly increase: {prev_phi} -> {new_phi}"
        prev_phi = new_phi
        total_repairs += 1
        total_flips += flips
        claim1_viols += c1v

    # Verify all vertices and all maximal bicliques see all tau colors
    for u in range(nS):
        assert len({color[idx] for idx, (a, b) in enumerate(edges) if a == u}) == tau
    for v in range(nT):
        assert len({color[idx] for idx, (a, b) in enumerate(edges) if b == v}) == tau
    for bi in range(len(bics)):
        assert len({color[idx] for idx in bic_edges[bi]}) == tau
    return color, total_repairs, total_flips, claim1_viols


def pack_dijoins_kempe(p, q, H_edges, s_sz, t_sz, arc_weights, tau, check_claim1=True):
    nS, nT = sum(s_sz), sum(t_sz)
    edges = []
    for (u, v), w in arc_weights.items():
        edges.extend([(u, v)] * w)
    init_color = konig_tau_coloring(nS, nT, edges, tau)
    color, rep, flp, c1v = run_potential_repair_loop(
        p, q, H_edges, s_sz, t_sz, edges, init_color, tau, check_claim1=check_claim1
    )
    return color, edges, rep, flp, c1v


def brute_force_verify_on_D(nS, nT, D_arcs, edges, color, tau):
    n = nS + nT
    col_edges = [[] for _ in range(tau)]
    for idx, (u, v) in enumerate(edges):
        col_edges[color[idx]].append((u, nS + v))
    D_shifted = [(u, nS + v) for u, v in D_arcs]
    dicut_count = 0
    for mask in range(1, (1 << n) - 1):
        is_dicut = True
        for a, b in D_shifted:
            if not ((mask >> a) & 1) and ((mask >> b) & 1):
                is_dicut = False
                break
        if not is_dicut:
            continue
        dicut_count += 1
        for k in range(tau):
            hit = False
            for a, b in col_edges[k]:
                if ((mask >> a) & 1) and not ((mask >> b) & 1):
                    hit = True
                    break
            assert hit, f"Color {k} missed dicut shore mask={mask}"
    return dicut_count


def generate_minimal_weights(D_arcs, cuts, tau, rng):
    w = [tau] * len(D_arcs)
    order = list(range(len(D_arcs)))
    rng.shuffle(order)
    for idx in order:
        while w[idx] > 0:
            w[idx] -= 1
            if any(sum(w[e] for e in c) < tau for c in cuts):
                w[idx] += 1
                break
    return {D_arcs[i]: w[i] for i in range(len(D_arcs)) if w[i] > 0}


def build_H_delta2(p, q, kind, rng):
    edges = set()
    if kind == "max_C4":
        k = min(p, q) // 2
        for t in range(k):
            edges.update([(2*t, 2*t), (2*t, 2*t+1), (2*t+1, 2*t), (2*t+1, 2*t+1)])
        if 2*k < p and 2*k < q:
            edges.add((2*k, 2*k))
    elif kind == "single_cycle":
        m = min(p, q)
        for i in range(m):
            edges.add((i, i))
            edges.add((i, (i + 1) % m))
    elif kind == "C4_plus_C6_plus_path":
        edges.update([(0,0),(0,1),(1,0),(1,1)])
        edges.update([(2,2),(2,3),(3,3),(3,4),(4,4),(4,2)])
        for i in range(5, min(p, q)):
            edges.add((i, i))
            if i + 1 < q:
                edges.add((i, i + 1))
    elif kind == "random_delta2":
        degS = [0] * p
        degT = [0] * q
        pairs = [(i, j) for i in range(p) for j in range(q)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if degS[i] < 2 and degT[j] < 2:
                edges.add((i, j))
                degS[i] += 1
                degT[j] += 1
    return sorted(edges)


def main():
    t0 = time.time()
    rng = random.Random(20261226)

    # Suite 1: Theorem 1 end-to-end (Delta(H)<=2, p,q>=7, singleton + blow-ups, tau in {2..5})
    configs = [
        (7, 7, "max_C4", [1]*7, [1]*7, [2, 3, 4]),
        (7, 7, "single_cycle", [1]*7, [1]*7, [2, 3, 4]),
        (7, 7, "C4_plus_C6_plus_path", [1]*7, [1]*7, [2, 3, 4]),
        (7, 8, "random_delta2", [1]*7, [1]*8, [2, 3, 4]),
        (8, 8, "max_C4", [1]*8, [1]*8, [2, 3, 4]),
        (8, 9, "C4_plus_C6_plus_path", [1]*8, [1]*9, [2, 3, 5]),
        (9, 9, "random_delta2", [1]*9, [1]*9, [2, 3, 5]),
        (7, 7, "C4_plus_C6_plus_path", [2,1,1,2,1,1,1], [1,2,1,1,2,1,1], [2, 3]),
        (8, 8, "max_C4", [2,1,2,1,1,1,1,1], [1,2,1,2,1,1,1,1], [2, 3]),
    ]
    s1_inst = 0
    s1_c1_viols = 0
    for p, q, kind, s_sz, t_sz, taus in configs:
        for tau in taus:
            for _ in range(10):
                H_edges = build_H_delta2(p, q, kind, rng)
                H_set = set(H_edges)
                s_cl = [i for i, sz in enumerate(s_sz) for _ in range(sz)]
                t_cl = [j for j, sz in enumerate(t_sz) for _ in range(sz)]
                nS, nT = len(s_cl), len(t_cl)
                D_arcs = [(u, v) for u in range(nS) for v in range(nT) if (s_cl[u], t_cl[v]) not in H_set]
                bics = maximal_bicliques_delta2(p, q, H_edges)
                cuts = [[i for i, (a, b) in enumerate(D_arcs) if a == u] for u in range(nS)]
                cuts += [[i for i, (a, b) in enumerate(D_arcs) if b == v] for v in range(nT)]
                for A, B in bics:
                    As, Bs = set(A), set(B)
                    cuts.append([i for i, (a, b) in enumerate(D_arcs) if s_cl[a] not in As and t_cl[b] not in Bs])
                arc_w = generate_minimal_weights(D_arcs, cuts, tau, rng)
                _, _, _, _, c1v = pack_dijoins_kempe(p, q, H_edges, s_sz, t_sz, arc_w, tau, check_claim1=True)
                s1_inst += 1
                s1_c1_viols += c1v
    assert s1_c1_viols == 0
    print(f"[Suite 1] Thm 1 end-to-end (Delta(H)<=2, p,q>=7, blow-ups): {s1_inst}/{s1_inst} PASS | claim1_viols={s1_c1_viols}")

    # Suite 2: Adversarial tight |E_{A0,B0}| = 2 Kempe-repair stress test on p, q in {7, 8}
    s2_tested = 0
    s2_flips = 0
    s2_c1_viols = 0
    for (p, q, kind) in [(7, 7, "max_C4"), (7, 7, "single_cycle"), (7, 7, "C4_plus_C6_plus_path"), (8, 8, "random_delta2")]:
        H_edges = build_H_delta2(p, q, kind, rng)
        H_set = set(H_edges)
        bics = maximal_bicliques_delta2(p, q, H_edges)
        bics_sets = [(set(A), set(B)) for A, B in bics]
        s_cl = list(range(p))
        t_cl = list(range(q))
        for _ in range(250):
            bi0 = rng.randrange(len(bics))
            A0, B0 = bics_sets[bi0]
            S_in = [u for u in range(p) if u in A0]
            S_out = [u for u in range(p) if u not in A0]
            T_in = [v for v in range(q) if v in B0]
            T_out = [v for v in range(q) if v not in B0]
            g1 = [(u, v) for u in S_out for v in T_in if (u, v) not in H_set]
            g2 = [(u, v) for u in S_in for v in T_out if (u, v) not in H_set]
            eab = [(u, v) for u in S_out for v in T_out if (u, v) not in H_set]
            edges, color = [], []
            for u in S_out:
                edges.append(rng.choice([(u, v) for (a, v) in g1 if a == u])); color.append(0)
            for v in T_in:
                if not any(b == v for (a, b) in edges):
                    edges.append(rng.choice([(u, v) for (u, b) in g1 if b == v])); color.append(0)
            for u in S_in:
                edges.append(rng.choice([(u, v) for (a, v) in g2 if a == u])); color.append(0)
            for v in T_out:
                if not any(b == v for (a, b) in edges):
                    edges.append(rng.choice([(u, v) for (u, b) in g2 if b == v])); color.append(0)
            for _ in range(2):
                edges.append(rng.choice(eab)); color.append(1)
            g12 = g1 + g2
            for u in range(p):
                if not any(a == u and c == 1 for (a, b), c in zip(edges, color)):
                    edges.append(rng.choice([(u, v) for (a, v) in g12 if a == u])); color.append(1)
            for v in range(q):
                if not any(b == v and c == 1 for (a, b), c in zip(edges, color)):
                    edges.append(rng.choice([(u, v) for (u, b) in g12 if b == v])); color.append(1)
            R_bics = [(As, Bs) for (As, Bs) in bics_sets if sum(1 for (u, v) in edges if u not in As and v not in Bs) >= 2]
            if (A0, B0) not in R_bics:
                continue
            _, flp, c1v = repair_2col(edges, color, p, q, s_cl, t_cl, R_bics, check_claim1=True)
            s2_tested += 1
            s2_flips += flp
            s2_c1_viols += c1v
    assert s2_c1_viols == 0
    print(f"[Suite 2] Adversarial tight |E_{{A0,B0}}|=2 Kempe stress: {s2_tested}/{s2_tested} PASS | flips={s2_flips}, claim1_viols={s2_c1_viols}")

    # Suite 3: Multi-color (tau in {3, 4, 5}) adversarial potential-increase Phi(c) loop on p, q >= 7 blow-ups
    s3_inst = 0
    s3_repairs = 0
    s3_flips = 0
    s3_c1_viols = 0
    for (p, q, kind, s_sz, t_sz) in [
        (7, 7, "max_C4", [2,1,1,1,1,1,1], [1,2,1,1,1,1,1]),
        (7, 7, "C4_plus_C6_plus_path", [1,2,1,1,2,1,1], [1,1,2,1,1,2,1]),
        (8, 8, "single_cycle", [1]*8, [1]*8),
    ]:
        H_edges = build_H_delta2(p, q, kind, rng)
        H_set = set(H_edges)
        bics = maximal_bicliques_delta2(p, q, H_edges)
        s_cl = [i for i, sz in enumerate(s_sz) for _ in range(sz)]
        t_cl = [j for j, sz in enumerate(t_sz) for _ in range(sz)]
        nS, nT = len(s_cl), len(t_cl)
        for tau in [3, 4, 5]:
            for _ in range(20):
                # Deliberately build a vertex-tau-coloring where color 0 misses E_{A0, B0} and color 1 misses E_{A1, B1}
                bi0 = rng.randrange(len(bics))
                bi1 = (bi0 + 1) % len(bics)
                edges, init_color = [], []
                for col in range(tau):
                    if col == 0:
                        A_f, B_f = set(bics[bi0][0]), set(bics[bi0][1])
                        avail = [(u, v) for u in range(nS) for v in range(nT)
                                 if (s_cl[u], t_cl[v]) not in H_set and (s_cl[u] in A_f or t_cl[v] in B_f)]
                    elif col == 1:
                        A_f, B_f = set(bics[bi1][0]), set(bics[bi1][1])
                        avail = [(u, v) for u in range(nS) for v in range(nT)
                                 if (s_cl[u], t_cl[v]) not in H_set and (s_cl[u] in A_f or t_cl[v] in B_f)]
                    else:
                        avail = [(u, v) for u in range(nS) for v in range(nT) if (s_cl[u], t_cl[v]) not in H_set]
                    for u in range(nS):
                        edges.append(rng.choice([(u, v) for (a, v) in avail if a == u]))
                        init_color.append(col)
                    for v in range(nT):
                        if not any(b == v and c == col for (a, b), c in zip(edges, init_color)):
                            edges.append(rng.choice([(u, v) for (u, b) in avail if b == v]))
                            init_color.append(col)
                # Ensure every biclique has total multiplicity >= tau by adding edges in color tau-1 if needed
                for A, B in bics:
                    As, Bs = set(A), set(B)
                    cnt = sum(1 for (u, v) in edges if s_cl[u] not in As and t_cl[v] not in Bs)
                    if cnt < tau:
                        eab = [(u, v) for u in range(nS) for v in range(nT)
                               if (s_cl[u], t_cl[v]) not in H_set and s_cl[u] not in As and t_cl[v] not in Bs]
                        for _ in range(tau - cnt):
                            edges.append(rng.choice(eab))
                            init_color.append(tau - 1)
                _, rep, flp, c1v = run_potential_repair_loop(
                    p, q, H_edges, s_sz, t_sz, edges, init_color, tau, check_claim1=True
                )
                assert rep >= 1
                s3_inst += 1
                s3_repairs += rep
                s3_flips += flp
                s3_c1_viols += c1v
    assert s3_c1_viols == 0
    print(f"[Suite 3] Multi-color Phi(c) repair loop (tau=3..5, blow-ups): {s3_inst}/{s3_inst} PASS | repairs={s3_repairs}, flips={s3_flips}, claim1_viols={s3_c1_viols}")

    # Suite 4: Proposition 2 — Universal min(p, q) <= 2 reduction with arbitrary Delta(H) + 2^n-2 brute force
    s4_inst = 0
    s4_shores = 0
    for q in [3, 4, 5]:
        for tau in [2, 3, 4]:
            for _ in range(15):
                B1 = set(rng.sample(range(q), rng.randint(1, q - 1)))
                rem = [j for j in range(q) if j not in B1]
                B2 = set(rng.sample(rem, rng.randint(0, len(rem))))
                H_edges = [(0, j) for j in B1] + [(1, j) for j in B2]
                H_set = set(H_edges)
                s_sz = [rng.randint(1, 2), rng.randint(1, 2)]
                t_sz = [1] * q
                if sum(s_sz) + sum(t_sz) > 10:
                    s_sz = [1, 1]
                s_cl = [i for i, sz in enumerate(s_sz) for _ in range(sz)]
                t_cl = [j for j, sz in enumerate(t_sz) for _ in range(sz)]
                nS, nT = len(s_cl), len(t_cl)
                D_arcs = [(u, v) for u in range(nS) for v in range(nT) if (s_cl[u], t_cl[v]) not in H_set]
                bics_p2 = []
                if B1: bics_p2.append(({0}, B1))
                if B2: bics_p2.append(({1}, B2))
                cuts = [[i for i, (a, b) in enumerate(D_arcs) if a == u] for u in range(nS)]
                cuts += [[i for i, (a, b) in enumerate(D_arcs) if b == v] for v in range(nT)]
                for As, Bs in bics_p2:
                    cuts.append([i for i, (a, b) in enumerate(D_arcs) if s_cl[a] not in As and t_cl[b] not in Bs])
                if any(len(c) == 0 for c in cuts):
                    continue
                arc_w = generate_minimal_weights(D_arcs, cuts, tau, rng)
                col_map = {}
                nxt_c = 0
                if B1:
                    for j in B1: col_map[j] = nxt_c
                    b1_id = nxt_c; nxt_c += 1
                if B2:
                    for j in B2: col_map[j] = nxt_c
                    b2_id = nxt_c; nxt_c += 1
                for j in range(q):
                    if j not in col_map:
                        col_map[j] = nxt_c; nxt_c += 1
                t_sz_red = [0] * nxt_c
                t_perm = []
                for cid in range(nxt_c):
                    verts = [v for v in range(nT) if col_map[t_cl[v]] == cid]
                    t_sz_red[cid] = len(verts)
                    t_perm.extend(verts)
                inv_t = {old_v: new_v for new_v, old_v in enumerate(t_perm)}
                H_red = []
                if B1: H_red.append((0, b1_id))
                if B2: H_red.append((1, b2_id))
                arc_w_red = {(u, inv_t[v]): w for (u, v), w in arc_w.items()}
                color, edges_red, _, _, _ = pack_dijoins_kempe(2, nxt_c, H_red, s_sz, t_sz_red, arc_w_red, tau, check_claim1=False)
                edges_orig = [(u, t_perm[v]) for (u, v) in edges_red]
                shores = brute_force_verify_on_D(nS, nT, D_arcs, edges_orig, color, tau)
                s4_inst += 1
                s4_shores += shores
    print(f"[Suite 4] Prop 2 (min(p,q)<=2, arbitrary Delta(H), 2^n-2 brute force): {s4_inst}/{s4_inst} PASS | dicut shores={s4_shores}")

    elapsed = time.time() - t0
    print(f"Elapsed: {elapsed:.2f}s")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
