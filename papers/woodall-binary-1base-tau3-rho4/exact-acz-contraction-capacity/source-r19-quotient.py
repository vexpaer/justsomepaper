#!/usr/bin/env python3
"""
Round 19 Verification Suite for W-1976 (Woodall's Conjecture)
Seat: G2-03 (neon3), Global & Counterexample Group

Pure Python 3 stdlib only; deterministic (fixed seed 20270203); zero floating point.
All discovered packings are independently and exhaustively verified for:
  1. Pairwise disjointness and exact edge partition (sum |F_c| == |E(Q)|)
  2. Exact strong connectivity of Q with each F_c reversed (exact dijoin check)
  3. Exact minimum dicut size tau(Q) via bitmask enumeration on the smaller side
  4. Equivalence to contracted-digraph strong connectivity Q / F_c whenever d_{F_c}(v)=1 for all v in R.

Focus (avoiding already-closed abelian cases per R19 instructions):
  - PART 1: Non-permuting subgroup coset incidence in simple non-abelian group A_5 (|G|=60)
  - PART 2: Multi-label non-abelian non-permuting S_4 (4,3) k=2 (beating Robbins 2k=4)
  - PART 3: Non-integer-proportion & mixed-degree macro graphs (beyond proportional layers)

General Woodall tau = nu remains strictly OPEN.
"""

from collections import deque
from itertools import permutations
import random


def gen_sub_idx(mul, gens):
    H = {0}
    q = deque([0])
    while q:
        g = q.popleft()
        for s in gens:
            h = mul(g, s)
            if h not in H:
                H.add(h)
                q.append(h)
    return frozenset(H)


def is_weakly_connected(nL, nR, edges):
    n = nL + nR
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(nL + v)
        adj[nL + v].append(u)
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


def is_contracted_strong(nL, nR, edges, F_indices, side="R"):
    """
    Contracted-Digraph Dijoin Criterion:
    If F has exactly 1 edge incident to every vertex on `side` (e.g. side='R', defining f: R -> L),
    then F is a dijoin of Q iff the contracted digraph Q/F on the opposite side (L) is strongly connected
    (with arc u1 -> u2 iff some v in f^{-1}(u2) is adjacent to u1 in Q).
    """
    if side == "R":
        f = [-1] * nR
        for ei in F_indices:
            u, v = edges[ei]
            assert f[v] == -1, "Multiple edges in F at R-vertex"
            f[v] = u
        assert all(x != -1 for x in f), "F does not cover all R-vertices"
        adj = [set() for _ in range(nL)]
        for u, v in edges:
            w = f[v]
            if u != w:
                adj[u].add(w)
        return is_strongly_connected(nL, [list(s) for s in adj])
    else:
        f = [-1] * nL
        for ei in F_indices:
            u, v = edges[ei]
            assert f[u] == -1, "Multiple edges in F at L-vertex"
            f[u] = v
        assert all(x != -1 for x in f), "F does not cover all L-vertices"
        adj = [set() for _ in range(nR)]
        for u, v in edges:
            w = f[u]
            if w != v:
                adj[w].add(v)
        return is_strongly_connected(nR, [list(s) for s in adj])


def min_dicut_exact(nL, nR, edges):
    adj_RtoL = [0] * nR
    degL = [0] * nL
    degR = [0] * nR
    for u, v in edges:
        adj_RtoL[v] |= (1 << u)
        degL[u] += 1
        degR[v] += 1
    delta = min(min(degL), min(degR))
    best = 10**9
    best_xy = None
    if nR <= 16:
        for maskR in range(1 << nR):
            reqL = 0
            r_deg = 0
            for v in range(nR):
                if (maskR >> v) & 1:
                    reqL |= adj_RtoL[v]
                    r_deg += degR[v]
            if reqL == 0:
                u_min = min(range(nL), key=lambda u: degL[u])
                val = degL[u_min]
                if val < best:
                    best = val
                    best_xy = (1, 0)
            else:
                l_deg = sum(degL[u] for u in range(nL) if (reqL >> u) & 1)
                val = l_deg - r_deg
                if val > 0 and val < best:
                    best = val
                    best_xy = (bin(reqL).count("1"), bin(maskR).count("1"))
        return best, best_xy, delta
    elif nL <= 16:
        # Handle maskL == all L explicitly (gives min degR)
        v_min = min(range(nR), key=lambda v: degR[v])
        best = degR[v_min]
        best_xy = (nL, nR - 1)
        for maskL in range(1, (1 << nL) - 1):
            compL = ((1 << nL) - 1) ^ maskL
            r_in = 0
            r_deg = 0
            for v in range(nR):
                if (adj_RtoL[v] & compL) == 0:
                    r_in |= (1 << v)
                    r_deg += degR[v]
            l_deg = sum(degL[u] for u in range(nL) if (maskL >> u) & 1)
            val = l_deg - r_deg
            if val > 0 and val < best:
                best = val
                best_xy = (bin(maskL).count("1"), bin(r_in).count("1"))
        return best, best_xy, delta
    return None, None, delta


def score_color(nL, nR, edges, color_edges):
    n = nL + nR
    Fset = set(color_edges)
    adj = [[] for _ in range(n)]
    radj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if i in Fset:
            adj[nL + v].append(u)
            radj[u].append(nL + v)
        else:
            adj[u].append(nL + v)
            radj[nL + v].append(u)
    order = []
    vis = [False] * n
    for s in range(n):
        if vis[s]:
            continue
        stk = [(s, 0)]
        vis[s] = True
        while stk:
            u, idx = stk[-1]
            if idx < len(adj[u]):
                stk[-1] = (u, idx + 1)
                v = adj[u][idx]
                if not vis[v]:
                    vis[v] = True
                    stk.append((v, 0))
            else:
                order.append(u)
                stk.pop()
    vis = [False] * n
    sccs = 0
    for s in reversed(order):
        if vis[s]:
            continue
        sccs += 1
        q = deque([s])
        vis[s] = True
        while q:
            u = q.popleft()
            for v in radj[u]:
                if not vis[v]:
                    vis[v] = True
                    q.append(v)
    return sccs - 1


def pack_by_side_ls(nL, nR, edges, k, side="R", seed=20270203, max_restarts=30, max_steps=4000):
    rng = random.Random(seed)
    nV = nL if side == "L" else nR
    by_V = [[] for _ in range(nV)]
    for i, (u, v) in enumerate(edges):
        by_V[u if side == "L" else v].append(i)
    for r in range(max_restarts):
        cols = [[] for _ in range(k)]
        assign = []
        for x in range(nV):
            inc = by_V[x]
            p = [c % k for c in range(len(inc))]
            rng.shuffle(p)
            assign.append(p)
            for ei, c in zip(inc, p):
                cols[c].append(ei)
        sc = [score_color(nL, nR, edges, cols[c]) for c in range(k)]
        if sum(sc) == 0:
            return cols, r, 0
        for step in range(max_steps):
            x = rng.randrange(nV)
            d = len(by_V[x])
            if d < 2:
                continue
            i1, i2 = rng.sample(range(d), 2)
            c1, c2 = assign[x][i1], assign[x][i2]
            if c1 == c2 or (sc[c1] == 0 and sc[c2] == 0):
                continue
            e1, e2 = by_V[x][i1], by_V[x][i2]
            assign[x][i1], assign[x][i2] = c2, c1
            cols[c1].remove(e1)
            cols[c1].append(e2)
            cols[c2].remove(e2)
            cols[c2].append(e1)
            nsc1 = score_color(nL, nR, edges, cols[c1])
            nsc2 = score_color(nL, nR, edges, cols[c2])
            delta = (nsc1 + nsc2) - (sc[c1] + sc[c2])
            if delta <= 0 or rng.random() < 0.05:
                sc[c1], sc[c2] = nsc1, nsc2
                if sum(sc) == 0:
                    return cols, r, step + 1
            else:
                assign[x][i1], assign[x][i2] = c1, c2
                cols[c1].remove(e2)
                cols[c1].append(e1)
                cols[c2].remove(e1)
                cols[c2].append(e2)
    return None, max_restarts, max_steps


def verify_exact_partition(nL, nR, edges, packing, check_contracted_side=None):
    seen = set()
    for F in packing:
        for ei in F:
            assert ei not in seen, "Overlap detected"
            seen.add(ei)
        assert is_dijoin_bipartite(nL, nR, edges, F), "Member is not a full dijoin"
        if check_contracted_side is not None:
            assert is_contracted_strong(nL, nR, edges, F, side=check_contracted_side), "Contracted criterion mismatch"
    assert len(seen) == len(edges), "Not a full partition of E(Q)"


def build_group_Q(nG, mul, K1, K2, phis=(0,)):
    def coset(g, K):
        return frozenset(mul(g, k) for k in K)
    L_cs = sorted({coset(g, K1) for g in range(nG)}, key=lambda c: sorted(c))
    R_cs = sorted({coset(g, K2) for g in range(nG)}, key=lambda c: sorted(c))
    L_i = {c: i for i, c in enumerate(L_cs)}
    R_i = {c: i for i, c in enumerate(R_cs)}
    edges = [(L_i[coset(g, K1)], R_i[coset(mul(g, phi), K2)]) for phi in phis for g in range(nG)]
    return len(L_cs), len(R_cs), edges


def build_macro_Q_Zm(nL_H, nR_H, macro_edges, m, K_L, K_R):
    def coset(g, K):
        return frozenset((g + k) % m for k in K)
    L_verts = []
    L_map = {}
    for u in range(nL_H):
        cs = sorted({coset(g, K_L[u]) for g in range(m)}, key=lambda c: sorted(c))
        for c in cs:
            L_map[(u, c)] = len(L_verts)
            L_verts.append((u, c))
    R_verts = []
    R_map = {}
    for v in range(nR_H):
        cs = sorted({coset(g, K_R[v]) for g in range(m)}, key=lambda c: sorted(c))
        for c in cs:
            R_map[(v, c)] = len(R_verts)
            R_verts.append((v, c))
    edges = []
    for (u_H, v_H, phi) in macro_edges:
        for g in range(m):
            edges.append((L_map[(u_H, coset(g, K_L[u_H]))], R_map[(v_H, coset((g + phi) % m, K_R[v_H]))]))
    return len(L_verts), len(R_verts), edges


def main():
    print("=" * 74)
    print("W-1976 ROUND 19 VERIFICATION SUITE (G2-03 / neon3)")
    print("General Woodall tau=nu remains strictly OPEN.")
    print("=" * 74)

    # ------------------------------------------------------------------
    # PART 1: Non-permuting subgroup coset incidence in A_5 (|G|=60)
    # ------------------------------------------------------------------
    print("\n[PART 1] Non-Permuting Subgroup Coset Incidence in Simple Group A_5 (|G|=60)")
    S5 = list(permutations(range(5)))
    A5 = [p for p in S5 if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
    A5_idx = {p: i for i, p in enumerate(A5)}
    def mul_A5(a, b):
        pa, pb = A5[a], A5[b]
        return A5_idx[tuple(pa[pb[i]] for i in range(5))]

    V4 = gen_sub_idx(mul_A5, [A5_idx[(1, 0, 3, 2, 4)], A5_idx[(2, 3, 0, 1, 4)]])
    C5 = gen_sub_idx(mul_A5, [A5_idx[(1, 2, 3, 4, 0)]])
    D3 = gen_sub_idx(mul_A5, [A5_idx[(1, 2, 0, 3, 4)], A5_idx[(1, 0, 2, 4, 3)]])
    D5 = gen_sub_idx(mul_A5, [A5_idx[(1, 2, 3, 4, 0)], A5_idx[(0, 4, 3, 2, 1)]])
    A4 = gen_sub_idx(mul_A5, [A5_idx[(1, 2, 0, 3, 4)], A5_idx[(1, 0, 3, 2, 4)]])

    a5_cases = [
        ("A_5 (A4, D3) = (12,6) [mult=3]", A4, D3),
        ("A_5 (D5, D3) = (10,6) [mult=2]", D5, D3),
        ("A_5 (D5, V4) = (10,4) [mult=2]", D5, V4),
        ("A_5 (D3, C5) = (6,5)  [simple]", D3, C5),
        ("A_5 (C5, V4) = (5,4)  [simple]", C5, V4),
    ]
    for name, K1, K2 in a5_cases:
        nL, nR, edges = build_group_Q(60, mul_A5, K1, K2, phis=(0,))
        assert is_weakly_connected(nL, nR, edges), f"{name}: disconnected"
        simple_m = len(set(edges))
        assert simple_m < nL * nR, f"{name}: unexpectedly complete (permuting)"
        tau, xy, delta = min_dicut_exact(nL, nR, edges)
        dR = len(K2)
        assert tau == dR == delta, f"{name}: tau={tau}, dR={dR}, delta={delta}"
        sol, r, st = pack_by_side_ls(nL, nR, edges, dR, side="R", seed=20270203)
        assert sol is not None, f"{name}: packing not found"
        verify_exact_partition(nL, nR, edges, sol, check_contracted_side="R")
        print(f"  {name}: nL={nL}, nR={nR}, simple={simple_m}/{nL*nR}, tau=nu={dR} (|X|,|Y|={xy}), sizes={[len(F) for F in sol]}, r={r}, st={st} (PASS)")

    # ------------------------------------------------------------------
    # PART 2: Multi-label non-abelian non-permuting S_4 (4,3) k=2
    # ------------------------------------------------------------------
    print("\n[PART 2] Multi-Label Non-Abelian Non-Permuting S_4 (4,3) k=2 (vs Robbins 2k=4)")
    S4 = list(permutations(range(4)))
    idx4 = {p: i for i, p in enumerate(S4)}
    def mul_S4(a, b):
        pa, pb = S4[a], S4[b]
        return idx4[tuple(pa[pb[i]] for i in range(4))]
    C4 = gen_sub_idx(mul_S4, [idx4[(1, 2, 3, 0)]])
    C3 = gen_sub_idx(mul_S4, [idx4[(1, 2, 0, 3)]])
    nL, nR, edges = build_group_Q(24, mul_S4, C4, C3, phis=(0, 1))
    assert is_weakly_connected(nL, nR, edges)
    tau, xy, delta = min_dicut_exact(nL, nR, edges)
    assert tau == 6 == delta
    sol, r, st = pack_by_side_ls(nL, nR, edges, 6, side="R", seed=20270203)
    assert sol is not None
    verify_exact_partition(nL, nR, edges, sol, check_contracted_side="R")
    print(f"  S_4 (4,3) k=2 [phi=0,1]: nL={nL}, nR={nR}, |E|={len(edges)}, tau=nu=6 (|X|,|Y|={xy}), sizes={[len(F) for F in sol]}, r={r}, st={st} (PASS, +2 over Robbins 4)")

    # ------------------------------------------------------------------
    # PART 3: Non-integer-proportion & mixed-degree macro graphs
    # ------------------------------------------------------------------
    print("\n[PART 3] Non-Integer-Proportion & Mixed-Degree Macro Graphs (Z_6 lifts)")
    me_23 = [(u, v, (u * v) % 6) for u in range(2) for v in range(3)]
    me_34 = [(u, v, (u * v) % 6) for u in range(3) for v in range(4)]
    me_33e = [(u, v, (u * v) % 6) for u in range(3) for v in range(3) if not (u == 2 and v == 2)]

    macro_cases = [
        ("K_{2,3}/Z_6 (3,2) [non-int 9:4]", 2, 3, me_23, [[0, 2, 4]] * 2, [[0, 3]] * 3, "R"),
        ("K_{3,4}/Z_6 (2,3) [non-int 8:9]", 3, 4, me_34, [[0, 3]] * 3, [[0, 2, 4]] * 4, "L"),
        ("K_{3,3}-e/Z_6 (2,2) [mixed 6,4,4]", 3, 3, me_33e, [[0, 3]] * 3, [[0, 3]] * 3, "L"),
        ("K_{3,3}-e/Z_6 hetero [mixed 6,9,6]", 3, 3, me_33e, [[0, 3], [0, 2, 4], [0, 2, 4]], [[0, 3], [0, 2, 4], [0, 2, 4]], "L"),
    ]
    for name, nLH, nRH, me, KL, KR, side in macro_cases:
        nL, nR, edges = build_macro_Q_Zm(nLH, nRH, me, 6, KL, KR)
        assert is_weakly_connected(nL, nR, edges), f"{name}: disconnected"
        tau, xy, delta = min_dicut_exact(nL, nR, edges)
        assert tau == delta, f"{name}: tau={tau} != delta={delta}"
        sol, r, st = pack_by_side_ls(nL, nR, edges, tau, side=side, seed=20270203)
        assert sol is not None, f"{name}: packing not found"
        # Only check contracted criterion when all vertices on `side` have degree exactly `tau`
        deg_side = [0] * (nL if side == "L" else nR)
        for u, v in edges:
            deg_side[u if side == "L" else v] += 1
        c_side = side if all(d == tau for d in deg_side) else None
        verify_exact_partition(nL, nR, edges, sol, check_contracted_side=c_side)
        print(f"  {name}: nL={nL}, nR={nR}, |E|={len(edges)}, delta=tau=nu={tau} (|X|,|Y|={xy}), contracted_chk={c_side is not None}, sizes={[len(F) for F in sol]}, r={r}, st={st} (PASS)")

    print("\n" + "=" * 74)
    print("ALL ROUND 19 VERIFICATION CHECKS: PASS")
    print("=" * 74)


if __name__ == "__main__":
    main()
