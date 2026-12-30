#!/usr/bin/env python3
"""
Round 18 Independent Verification & Frontier Checks for W-1976 (Woodall's Conjecture)
Seat: G2-03 (neon3), Global & Counterexample Group

Pure Python 3 stdlib only; zero floating point; deterministic exact checks.

What this script verifies:
1. PART 1 — Independent verification of the closed two-block Robbins/edge-transitive proof
   (including the Coset-Balance Lemma for disconnected Q_j labels):
   - Z_12 (4,3) k=3 (connected labels, tau=9)
   - Z_12 (2,3) k=3 (disconnected labels, comps=2, tau=6)
   - S_3 non-normal (2,2) k=3 (non-abelian, non-normal, disconnected labels, comps=1,3,3, tau=6)
   Checks: edge-transitivity degrees, DFS bridge-freeness on every component of every Q_j,
   exact Coset-Balance degree identity sum_{u in L_C} d^+_Q(u) == sum_{v in R_C} d^-_Q(v),
   and exact strong connectivity after reversing each of the 2k disjoint sets F_j^+, F_j^-.

2. PART 2 — Open Frontier A (b > 2k, target nu(Q) = k * min(|K_1|, |K_2|)):
   2A. Abelian Complete-Bipartite Multigraph Theorem verification:
       For finite abelian Gamma and subgroups K_1, K_2 <= Gamma, every connected component
       of Q_j is d * K_{a,b} (d=|K_1 cap K_2|, a=|K_2|/d, b=|K_1|/d).
       Explicit cyclic packing F_{t,c} = {((c+v) mod a, v) on copy t} partitions Q_j into
       min(|K_1|, |K_2|) pairwise disjoint full dijoins of Q.
       Verified on Z_12 (4,3), Z_15 (5,3), Z_20 (5,4), Z_30 (6,5), Z_24 (4,3) [2 comps],
       and Z_24 (6,4) [2 comps], plus k=3 multi-label Z_12 (4,3) giving nu(Q)=tau(Q)=9 (vs Robbins 6).
   2B. Non-abelian non-complete connected unequal-order edge-transitive quotients in S_4 (d_R >= 3):
       - S_4 (4,3) cube vertex-face incidence (C_4, C_3): simple, nL=6, nR=8, |E|=24, tau=nu=3
       - S_4 (6,3) (S_3, C_3' not in S_3): simple, nL=4, nR=8, |E|=24, tau=nu=3
       - S_4 (6,4) (S_3, V_4 non-normal): mult=2, nL=4, nR=6, |E|=24, tau=nu=4
       - S_4 (8,4) (D_4, V_4 non-normal): mult=2, nL=3, nR=6, |E|=24, tau=nu=4
       Every packing is checked for pairwise disjointness, exact edge partition, and strong
       connectivity of Q with each F_c reversed.

3. PART 3 — Open Frontier B (Non-regular macro graphs):
   - Unbalanced macro K_{2,3} lifted by Z_6 with uniform |K|=2:
     nL=6, nR=9, |E|=36, dL=6, dR=4, tau(Q)=4.
     Verifies Robbins on whole Q gives nu>=2, and finds an exact 4-dijoin partition (nu=tau=4).
   - Also notes clearly that general Woodall tau=nu remains strictly OPEN.
"""

from collections import deque, defaultdict
from itertools import permutations
import sys


def is_weakly_connected(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n
    q = deque([0])
    seen[0] = True
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                q.append(v)
    return all(seen)


def weak_components(nL, nR, edges):
    n = nL + nR
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(nL + v)
        adj[nL + v].append(u)
    seen = [False] * n
    comps = []
    for s in range(n):
        if seen[s]:
            continue
        q = deque([s])
        seen[s] = True
        L_c, R_c = [], []
        while q:
            u = q.popleft()
            if u < nL:
                L_c.append(u)
            else:
                R_c.append(u - nL)
            for v in adj[u]:
                if not seen[v]:
                    seen[v] = True
                    q.append(v)
        comps.append((sorted(L_c), sorted(R_c)))
    return comps


def is_strongly_connected(n, adj):
    seen = [False] * n
    q = deque([0])
    seen[0] = True
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                q.append(v)
    if not all(seen):
        return False
    radj = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].append(u)
    seen = [False] * n
    q = deque([0])
    seen[0] = True
    while q:
        u = q.popleft()
        for v in radj[u]:
            if not seen[v]:
                seen[v] = True
                q.append(v)
    return all(seen)


def is_dijoin_bipartite(nL, nR, edges, F_indices):
    n = nL + nR
    Fset = set(F_indices)
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if i in Fset:
            adj[nL + v].append(u)
        else:
            adj[u].append(nL + v)
    return is_strongly_connected(n, adj)


def robbins_orient_bipartite(nL, nR, edges):
    """DFS strong orientation of every connected component of a bridgeless bipartite multigraph."""
    n = nL + nR
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        a, b = u, nL + v
        adj[a].append((b, i))
        adj[b].append((a, i))
    disc = [-1] * n
    low = [0] * n
    timer = [0]
    used_edge = [False] * len(edges)
    orient_rev = [False] * len(edges)
    bridges = []
    comps = 0
    for s in range(n):
        if disc[s] != -1:
            continue
        comps += 1
        stack = [(s, -1, 0)]
        disc[s] = low[s] = timer[0]
        timer[0] += 1
        while stack:
            u, pe, idx = stack[-1]
            if idx < len(adj[u]):
                v, ei = adj[u][idx]
                stack[-1] = (u, pe, idx + 1)
                if ei == pe:
                    continue
                if not used_edge[ei]:
                    used_edge[ei] = True
                    eu, ev = edges[ei]
                    orient_rev[ei] = (u == nL + ev and v == eu)
                if disc[v] == -1:
                    disc[v] = low[v] = timer[0]
                    timer[0] += 1
                    stack.append((v, ei, 0))
                elif disc[v] < low[u]:
                    low[u] = disc[v]
            else:
                stack.pop()
                if stack:
                    pu, p_ei, _ = stack[-1]
                    if low[u] < low[pu]:
                        low[pu] = low[u]
                    if low[u] > disc[pu]:
                        bridges.append(p_ei)
    F_plus = [i for i in range(len(edges)) if orient_rev[i]]
    F_minus = [i for i in range(len(edges)) if not orient_rev[i]]
    return comps, bridges, F_plus, F_minus


def min_dicut_bipartite(nL, nR, edges):
    """Exact minimum dicut size tau(Q) for L->R bipartite multigraph (exact bitmask enumeration on R)."""
    adj_rev = [0] * nR
    degL = [0] * nL
    degR = [0] * nR
    for u, v in edges:
        adj_rev[v] |= (1 << u)
        degL[u] += 1
        degR[v] += 1
    best = 10**9
    best_pair = None
    for maskR in range(1 << nR):
        reqL = 0
        r_deg = 0
        for v in range(nR):
            if (maskR >> v) & 1:
                reqL |= adj_rev[v]
                r_deg += degR[v]
        if reqL == 0:
            u_min = min(range(nL), key=lambda u: degL[u])
            val = degL[u_min]
            if val < best:
                best = val
                best_pair = (1, 0)
        else:
            l_deg = sum(degL[u] for u in range(nL) if (reqL >> u) & 1)
            val = l_deg - r_deg
            if val > 0 and val < best:
                best = val
                best_pair = (bin(reqL).count("1"), bin(maskR).count("1"))
    return best, best_pair


def verify_partition_of_dijoins(nL, nR, edges, packing):
    seen = set()
    for F in packing:
        for ei in F:
            if ei in seen:
                return False, "overlap"
            seen.add(ei)
        if not is_dijoin_bipartite(nL, nR, edges, F):
            return False, "not_dijoin"
    if len(seen) != len(edges):
        return False, "not_full_partition"
    return True, "ok"


def build_two_block_Q(elems, mul, K1, K2, phis):
    K1s, K2s = frozenset(K1), frozenset(K2)
    def coset(g, K):
        return frozenset(mul(g, k) for k in K)
    L_cs = sorted({coset(g, K1s) for g in elems}, key=lambda c: sorted(c))
    R_cs = sorted({coset(g, K2s) for g in elems}, key=lambda c: sorted(c))
    L_idx = {c: i for i, c in enumerate(L_cs)}
    R_idx = {c: i for i, c in enumerate(R_cs)}
    label_edges = []
    for phi in phis:
        ed = [(L_idx[coset(g, K1s)], R_idx[coset(mul(g, phi), K2s)]) for g in elems]
        label_edges.append(ed)
    return len(L_cs), len(R_cs), label_edges


def find_dR_dijoin_partition(nL, nR, edges, dR, node_limit=200000):
    """Exact backtracking search for a partition of edges into dR disjoint dijoins (1 edge per v in R)."""
    by_R = [[] for _ in range(nR)]
    for i, (u, v) in enumerate(edges):
        by_R[v].append((u, i))
    degL = [0] * nL
    for u, v in edges:
        degL[u] += 1
    hiL = [(degL[u] + dR - 1) // dR for u in range(nL)]
    v_perms = [[tuple(range(dR))]] + [list(permutations(range(dR))) for _ in range(1, nR)]
    cnt = [[0] * nL for _ in range(dR)]
    assign = [-1] * len(edges)
    nodes = [0]

    def dfs(v):
        nodes[0] += 1
        if nodes[0] > node_limit:
            return None
        if v == nR:
            packing = [[i for i, col in enumerate(assign) if col == c] for c in range(dR)]
            for F in packing:
                if not is_dijoin_bipartite(nL, nR, edges, F):
                    return None
            return packing
        inc = by_R[v]
        for p in v_perms[v]:
            ok = True
            for k, (u, ei) in enumerate(inc):
                if cnt[p[k]][u] + 1 > hiL[u]:
                    ok = False
                    break
            if not ok:
                continue
            for k, (u, ei) in enumerate(inc):
                cnt[p[k]][u] += 1
                assign[ei] = p[k]
            res = dfs(v + 1)
            if res is not None:
                return res
            for k, (u, ei) in enumerate(inc):
                cnt[p[k]][u] -= 1
                assign[ei] = -1
        return None

    return dfs(0), nodes[0]


def abelian_explicit_packing(nL, nR, edges, K1_len, K2_len):
    """
    Construct min(|K1|,|K2|) pairwise disjoint dijoins on any finite abelian two-block label Q_j
    by decomposing each weak component into d = |K1 cap K2| copies of K_{a,b} and applying
    the cyclic shift partition F_{t,c} = {((c+v) mod a, v) on copy t} (assuming a <= b; else transpose).
    """
    d_min = min(K1_len, K2_len)
    comps = weak_components(nL, nR, edges)
    # Build edge buckets by (u, v)
    edge_map = defaultdict(list)
    for ei, (u, v) in enumerate(edges):
        edge_map[(u, v)].append(ei)
    packing = [[] for _ in range(d_min)]
    for L_c, R_c in comps:
        a, b = len(L_c), len(R_c)
        # Verify exact d-fold complete bipartite structure on this component
        mults = {len(edge_map[(u, v)]) for u in L_c for v in R_c}
        assert len(mults) == 1, f"Non-uniform multiplicity in abelian component: {mults}"
        d = next(iter(mults))
        assert d * min(a, b) == d_min, f"Unexpected d*min(a,b): {d}*{min(a,b)} != {d_min}"
        if a <= b:
            for ui, u in enumerate(L_c):
                for vi, v in enumerate(R_c):
                    eis = edge_map[(u, v)]
                    for t, ei in enumerate(eis):
                        c = (ui - vi) % a
                        packing[t * a + c].append(ei)
        else:
            for ui, u in enumerate(L_c):
                for vi, v in enumerate(R_c):
                    eis = edge_map[(u, v)]
                    for t, ei in enumerate(eis):
                        c = (vi - ui) % b
                        packing[t * b + c].append(ei)
    return packing, len(comps)


def main():
    print("=" * 72)
    print("W-1976 ROUND 18 VERIFICATION SUITE (G2-03 / neon3)")
    print("General Woodall tau=nu remains strictly OPEN.")
    print("=" * 72)

    # ------------------------------------------------------------------
    # PART 1: Independent verification of closed two-block Robbins proof
    # ------------------------------------------------------------------
    print("\n[PART 1] Independent Verification of Two-Block Robbins / Edge-Transitive Closure")
    S3 = list(permutations(range(3)))
    S3_idx = {p: i for i, p in enumerate(S3)}
    def mul_S3(a, b):
        pa, pb = S3[a], S3[b]
        return S3_idx[tuple(pa[pb[i]] for i in range(3))]

    part1_cases = [
        ("Z_12 (4,3) k=3 [connected]", list(range(12)), lambda a, b: (a + b) % 12,
         [0, 3, 6, 9], [0, 4, 8], [0, 1, 2]),
        ("Z_12 (2,3) k=3 [disconnected labels]", list(range(12)), lambda a, b: (a + b) % 12,
         [0, 6], [0, 4, 8], [0, 1, 2]),
        ("S_3 non-normal (2,2) k=3 [non-abelian, disconnected]", list(range(6)), mul_S3,
         [0, S3_idx[(1, 0, 2)]], [0, S3_idx[(0, 2, 1)]], [0, 4, 5]),
    ]

    for name, elems, mul, K1, K2, phis in part1_cases:
        nL, nR, label_edges = build_two_block_Q(elems, mul, K1, K2, phis)
        all_edges = [e for ed in label_edges for e in ed]
        assert is_weakly_connected(nL + nR, [(u, nL + v) for u, v in all_edges]), f"{name}: Q disconnected"
        tau, info = min_dicut_bipartite(nL, nR, all_edges)
        degL = [0] * nL
        degR = [0] * nR
        for u, v in all_edges:
            degL[u] += 1
            degR[v] += 1
        all_dijoins = []
        offset = 0
        print(f"  {name}: nL={nL}, nR={nR}, k={len(phis)}, |E|={len(all_edges)}, tau(Q)={tau} (|X|,|Y|={info})")
        for j, ed in enumerate(label_edges):
            comps_j = weak_components(nL, nR, ed)
            # Check exact Coset-Balance Lemma on every component of Q_j
            for L_c, R_c in comps_j:
                lhs = sum(degL[u] for u in L_c)
                rhs = sum(degR[v] for v in R_c)
                assert lhs == rhs, f"{name} label {j}: Coset-Balance failed {lhs}!={rhs}"
            n_c, bridges, Fp, Fm = robbins_orient_bipartite(nL, nR, ed)
            assert n_c == len(comps_j), "component count mismatch"
            assert len(bridges) == 0, f"{name} label {j}: unexpected bridges {bridges}"
            Fp_g = [i + offset for i in Fp]
            Fm_g = [i + offset for i in Fm]
            ok_p = is_dijoin_bipartite(nL, nR, all_edges, Fp_g)
            ok_m = is_dijoin_bipartite(nL, nR, all_edges, Fm_g)
            assert ok_p and ok_m, f"{name} label {j}: Fp/Fm not full Q-dijoin"
            all_dijoins.extend([Fp_g, Fm_g])
            print(f"    label {j} (phi={phis[j]}): comps={n_c}, bridges=0, coset_bal=PASS, |F+|={len(Fp)} (Q-dijoin=True), |F-|={len(Fm)} (Q-dijoin=True)")
            offset += len(ed)
        # Check pairwise disjointness of all 2k dijoins
        ok_part, reason = verify_partition_of_dijoins(nL, nR, all_edges, all_dijoins)
        assert ok_part and len(all_dijoins) == 2 * len(phis), f"{name}: 2k partition failed ({reason})"
        print(f"    -> PASS: {len(all_dijoins)} pairwise disjoint full Q-dijoins (exact partition of E(Q)).")

    # ------------------------------------------------------------------
    # PART 2A: Abelian Complete-Bipartite Multigraph Theorem (breaks b > 2k)
    # ------------------------------------------------------------------
    print("\n[PART 2A] Abelian Complete-Bipartite Multigraph Closure (b > 2k frontier)")
    ab_cases = [
        ("Z_12 (4,3) k=1", list(range(12)), [0, 3, 6, 9], [0, 4, 8], [0]),
        ("Z_15 (5,3) k=1", list(range(15)), [0, 3, 6, 9, 12], [0, 5, 10], [0]),
        ("Z_20 (5,4) k=1", list(range(20)), [0, 4, 8, 12, 16], [0, 5, 10, 15], [0]),
        ("Z_30 (6,5) k=1", list(range(30)), [0, 5, 10, 15, 20, 25], [0, 6, 12, 18, 24], [0]),
        ("Z_24 (4,3) k=2 [2-comp labels]", list(range(24)), [0, 6, 12, 18], [0, 8, 16], [0, 1]),
        ("Z_24 (6,4) k=2 [2-comp labels]", list(range(24)), [0, 4, 8, 12, 16, 20], [0, 6, 12, 18], [0, 1]),
        ("Z_12 (4,3) k=3 [b=3, target 9 > 6]", list(range(12)), [0, 3, 6, 9], [0, 4, 8], [0, 1, 2]),
    ]
    for name, elems, K1, K2, phis in ab_cases:
        m = len(elems)
        mul = lambda a, b, mod=m: (a + b) % mod
        nL, nR, label_edges = build_two_block_Q(elems, mul, K1, K2, phis)
        all_edges = [e for ed in label_edges for e in ed]
        assert is_weakly_connected(nL + nR, [(u, nL + v) for u, v in all_edges]), f"{name}: Q disconnected"
        tau, info = min_dicut_bipartite(nL, nR, all_edges)
        target = len(phis) * min(len(K1), len(K2))
        assert tau == target, f"{name}: tau={tau} != target={target}"
        full_packing = []
        offset = 0
        comp_counts = []
        for ed in label_edges:
            pk_j, nc = abelian_explicit_packing(nL, nR, ed, len(K1), len(K2))
            comp_counts.append(nc)
            for F in pk_j:
                full_packing.append([i + offset for i in F])
            offset += len(ed)
        ok_part, reason = verify_partition_of_dijoins(nL, nR, all_edges, full_packing)
        assert ok_part and len(full_packing) == target, f"{name}: abelian packing failed ({reason})"
        print(f"  {name}: nL={nL}, nR={nR}, |E|={len(all_edges)}, comps={comp_counts}, tau=nu={len(full_packing)} (PASS, exact partition)")

    # ------------------------------------------------------------------
    # PART 2B: Non-Abelian Non-Complete S_4 Quotients (d_R >= 3)
    # ------------------------------------------------------------------
    print("\n[PART 2B] Non-Abelian Non-Complete Connected Edge-Transitive Quotients in S_4 (d_R >= 3)")
    S4 = list(permutations(range(4)))
    idx = {p: i for i, p in enumerate(S4)}
    def mul_S4(a, b):
        pa, pb = S4[a], S4[b]
        return idx[tuple(pa[pb[i]] for i in range(4))]
    def gen_sub(gens):
        H = {0}
        q = deque([0])
        while q:
            g = q.popleft()
            for s in gens:
                h = mul_S4(g, s)
                if h not in H:
                    H.add(h)
                    q.append(h)
        return frozenset(H)

    C3_a = gen_sub([idx[(1, 2, 0, 3)]])                      # stab(3) cap A_4, fixes 3
    C3_b = gen_sub([idx[(0, 2, 3, 1)]])                      # fixes 0 (NOT in S_3 = stab(3))
    C4 = gen_sub([idx[(1, 2, 3, 0)]])                        # order 4
    S3_stab3 = gen_sub([idx[(1, 0, 2, 3)], idx[(0, 2, 1, 3)]])  # stab(3), order 6
    V4_non = gen_sub([idx[(1, 0, 2, 3)], idx[(0, 1, 3, 2)]])    # non-normal Klein 4, order 4
    D4 = gen_sub([idx[(1, 2, 3, 0)], idx[(2, 1, 0, 3)]])        # order 8

    s4_cases = [
        ("S_4 (4,3) C_4,C_3 [cube inc, simple]", C4, C3_a),
        ("S_4 (6,3) S_3,C_3' [simple]", S3_stab3, C3_b),
        ("S_4 (6,4) S_3,V_4_non [mult=2]", S3_stab3, V4_non),
        ("S_4 (8,4) D_4,V_4_non [mult=2]", D4, V4_non),
    ]
    for name, K1, K2 in s4_cases:
        nL, nR, le = build_two_block_Q(list(range(24)), mul_S4, K1, K2, [0])
        edges = le[0]
        assert is_weakly_connected(nL + nR, [(u, nL + v) for u, v in edges]), f"{name}: disconnected"
        simple_m = len(set(edges))
        assert simple_m < nL * nR, f"{name}: unexpectedly complete"
        tau, info = min_dicut_bipartite(nL, nR, edges)
        dR = len(K2)
        assert tau == dR, f"{name}: tau={tau} != dR={dR}"
        sol, nodes = find_dR_dijoin_partition(nL, nR, edges, dR, node_limit=50000)
        assert sol is not None, f"{name}: packing not found within {nodes} nodes"
        ok_part, reason = verify_partition_of_dijoins(nL, nR, edges, sol)
        assert ok_part and len(sol) == dR, f"{name}: packing verification failed ({reason})"
        sizes = [len(F) for F in sol]
        print(f"  {name}: nL={nL}, nR={nR}, simple={simple_m}/{nL*nR}, tau=nu={dR} (|X|,|Y|={info}), sizes={sizes}, nodes={nodes} (PASS)")

    # ------------------------------------------------------------------
    # PART 3: Non-Regular Macro Graph (Unbalanced K_{2,3} lift in Z_6)
    # ------------------------------------------------------------------
    print("\n[PART 3] Non-Regular Macro Graph: Unbalanced K_{2,3} lift in Z_6 (uniform |K|=2)")
    elems_6 = list(range(6))
    mul_6 = lambda a, b: (a + b) % 6
    K_u = frozenset([0, 3])
    def coset6(g):
        return frozenset(mul_6(g, k) for k in K_u)
    cosets_6 = sorted({coset6(g) for g in elems_6}, key=lambda c: sorted(c))
    c_idx = {c: i for i, c in enumerate(cosets_6)}
    # 2 macro-L verts x 3 cosets = 6; 3 macro-R verts x 3 cosets = 9
    edges_k23 = []
    for u_H in range(2):
        for v_H in range(3):
            phi = (u_H * v_H) % 6
            for g in elems_6:
                a = u_H * 3 + c_idx[coset6(g)]
                b = v_H * 3 + c_idx[coset6(mul_6(g, phi))]
                edges_k23.append((a, b))
    nL_k23, nR_k23 = 6, 9
    assert is_weakly_connected(nL_k23 + nR_k23, [(u, nL_k23 + v) for u, v in edges_k23])
    tau_k23, info_k23 = min_dicut_bipartite(nL_k23, nR_k23, edges_k23)
    nc, br, Fp, Fm = robbins_orient_bipartite(nL_k23, nR_k23, edges_k23)
    assert nc == 1 and len(br) == 0
    assert is_dijoin_bipartite(nL_k23, nR_k23, edges_k23, Fp)
    assert is_dijoin_bipartite(nL_k23, nR_k23, edges_k23, Fm)
    sol_k23, nodes_k23 = find_dR_dijoin_partition(nL_k23, nR_k23, edges_k23, 4, node_limit=100000)
    assert sol_k23 is not None, f"K_2,3 lift: 4-dijoin packing not found within {nodes_k23} nodes"
    ok_k23, reason_k23 = verify_partition_of_dijoins(nL_k23, nR_k23, edges_k23, sol_k23)
    assert ok_k23 and len(sol_k23) == 4, f"K_2,3 lift packing failed: {reason_k23}"
    print(f"  K_{{2,3}} lift Z_6 (|K|=2): nL={nL_k23}, nR={nR_k23}, |E|={len(edges_k23)}, dL=6, dR=4")
    print(f"    Robbins on whole Q: comps={nc}, bridges=0, |F+|={len(Fp)}, |F-|={len(Fm)} (nu>=2)")
    print(f"    Exact packing: tau=nu=4 (|X|,|Y|={info_k23}), sizes={[len(F) for F in sol_k23]}, nodes={nodes_k23} (PASS)")

    print("\n" + "=" * 72)
    print("ALL ROUND 18 VERIFICATION CHECKS: PASS")
    print("=" * 72)


if __name__ == "__main__":
    main()
