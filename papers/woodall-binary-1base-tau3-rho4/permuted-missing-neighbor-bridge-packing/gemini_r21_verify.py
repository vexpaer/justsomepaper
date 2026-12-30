#!/usr/bin/env python3
"""
Round 21 Pure-Integer Verification Suite for W-1976 (Woodall's Conjecture)
Seat: G2-03 (neon3), Global & Counterexample Group

100% pure Python 3 stdlib; ZERO floating point; ZERO RNG; 100% deterministic.

Structural focus (stopping extension of proportional families per R21 instructions):
  - Exact SCC cut-defect potential:
      Phi(F) = sum_{c=0}^{k-1} (scc(D union F_c^{-1}) - 1)
    Notice Phi(F) == 0 iff F_0, ..., F_{k-1} are k pairwise disjoint dijoins of D
    (using the exact iff augmentation D union F_c^{-1}, retaining ALL original arcs of D).
  - Theorem (Pigeonhole Source/Sink-SCC Surplus Lemma — universal for ALL digraphs):
    If tau(D) = k >= 2 and F_c misses a source SCC cut d^+(S^+) (or sink SCC cut d^-(S^-))
    of D union F_c^{-1}, then |d^+(S^+)| >= k and d^+(S^+) cap F_c = empty force at least
    one color c' != c to satisfy |d^+(S^+) cap F_{c'}| >= 2.
  - Deterministic cut-connectivity improver (starting from naive round-robin ei % k):
    (1) Safe 1-arc transfer across a source/sink SCC cut strictly decreasing Phi(F).
    (2) Exact 2-arc exchange (e1: c' -> c, e2: c -> c') preserving cut balance and
        strictly decreasing Phi(F) when every 1-arc transfer is blocked by a critical cut.

Tested across:
  - PART 1: Non-proportional & mixed-degree Z_6 macro lifts (no proportional layers,
            no uniform d_F(v)=1 assumption required)
  - PART 2: Non-permuting simple-group A_5 coset incidence quotients (|G|=60, d_R >= 4)
  - PART 3: Multi-label non-abelian non-permuting S_4 (4,3) k=2 (tau=nu=6)

General Woodall tau = nu remains strictly OPEN.
"""

from collections import deque
from itertools import permutations


def sccs_of_aug(n, edges, F_set):
    """Exact SCC decomposition of D union F^{-1} (retaining ALL original arcs of D)."""
    adj = [[] for _ in range(n)]
    radj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        radj[v].append(u)
    for i in F_set:
        u, v = edges[i]
        adj[v].append(u)
        radj[u].append(v)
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
    comp = [-1] * n
    cid = 0
    for s in reversed(order):
        if comp[s] != -1:
            continue
        q = deque([s])
        comp[s] = cid
        while q:
            u = q.popleft()
            for v in radj[u]:
                if comp[v] == -1:
                    comp[v] = cid
                    q.append(v)
        cid += 1
    if cid == 1:
        return 1, comp, [], []
    has_in = [False] * cid
    has_out = [False] * cid
    for u, v in edges:
        cu, cv = comp[u], comp[v]
        if cu != cv:
            has_out[cu] = True
            has_in[cv] = True
    for i in F_set:
        u, v = edges[i]
        cu, cv = comp[u], comp[v]
        if cu != cv:
            has_out[cv] = True
            has_in[cu] = True
    sources = [c for c in range(cid) if not has_in[c]]
    sinks = [c for c in range(cid) if not has_out[c]]
    return cid, comp, sources, sinks


def is_dijoin_exact_iff(n, edges, F_set):
    return sccs_of_aug(n, edges, F_set)[0] == 1


def verify_exact_partition(n, edges, F_list):
    seen = set()
    for c, F in enumerate(F_list):
        for ei in F:
            assert ei not in seen, f"Duplicate edge {ei} in color {c}"
            seen.add(ei)
        assert is_dijoin_exact_iff(n, edges, F), f"Color {c} is not a dijoin"
    assert len(seen) == len(edges), "Not a full partition of E(D)"


def improve_cut_connectivity(n, edges, k, F_init, max_iters=300):
    """
    Deterministic pure-integer monotonic descent on Phi(F) = sum_c (scc(D union F_c^{-1}) - 1).
    At every step with Phi(F) > 0, checks the Pigeonhole Surplus Lemma on every source/sink SCC cut.
    """
    F = [set(s) for s in F_init]
    pigeonhole_checks = 0
    moves_1 = 0
    moves_2 = 0
    phi_prev = sum(sccs_of_aug(n, edges, F[c])[0] - 1 for c in range(k))
    phi_0 = phi_prev

    for _ in range(max_iters):
        sccs_info = [sccs_of_aug(n, edges, F[c]) for c in range(k)]
        phi = sum(info[0] - 1 for info in sccs_info)
        assert phi <= phi_prev, "Non-monotonic Phi detected"
        phi_prev = phi
        if phi == 0:
            return F, phi_0, 0, moves_1, moves_2, pigeonhole_checks, "SOLVED"

        # Verify Pigeonhole Surplus Lemma on every source SCC cut d^+(S^+) and sink SCC cut d^-(S^-)
        owner = [-1] * len(edges)
        for col in range(k):
            for ei in F[col]:
                owner[ei] = col
        for c in range(k):
            cid_c, comp_c, sources_c, sinks_c = sccs_info[c]
            if cid_c == 1:
                continue
            for sc in sources_c:
                cut = [ei for ei, (u, v) in enumerate(edges) if comp_c[u] == sc and comp_c[v] != sc]
                assert len(cut) >= k, f"Source SCC cut smaller than k: {len(cut)} < {k}"
                counts = [0] * k
                for ei in cut:
                    counts[owner[ei]] += 1
                assert counts[c] == 0, "Source SCC cut unexpectedly hit by F_c"
                assert max(counts) >= 2, "Pigeonhole Surplus Lemma violated"
                pigeonhole_checks += 1
            for sk in sinks_c:
                cut = [ei for ei, (u, v) in enumerate(edges) if comp_c[v] == sk and comp_c[u] != sk]
                assert len(cut) >= k, f"Sink SCC cut smaller than k: {len(cut)} < {k}"
                counts = [0] * k
                for ei in cut:
                    counts[owner[ei]] += 1
                assert counts[c] == 0, "Sink SCC cut unexpectedly hit by F_c"
                assert max(counts) >= 2, "Pigeonhole Surplus Lemma violated"
                pigeonhole_checks += 1

        # (1) Best 1-arc transfer across a source/sink SCC cut strictly reducing Phi
        best_move = None
        for c in range(k):
            cid_c, comp_c, sources_c, sinks_c = sccs_info[c]
            if cid_c == 1:
                continue
            cand = set()
            for sc in sources_c:
                for ei, (u, v) in enumerate(edges):
                    if comp_c[u] == sc and comp_c[v] != sc:
                        cand.add(ei)
            for sk in sinks_c:
                for ei, (u, v) in enumerate(edges):
                    if comp_c[v] == sk and comp_c[u] != sk:
                        cand.add(ei)
            for ei in sorted(cand):
                cp = owner[ei]
                if cp == c:
                    continue
                F[cp].remove(ei)
                F[c].add(ei)
                nc = sccs_of_aug(n, edges, F[c])[0]
                ncp = sccs_of_aug(n, edges, F[cp])[0]
                delta = (nc - 1 + ncp - 1) - (sccs_info[c][0] - 1 + sccs_info[cp][0] - 1)
                F[c].remove(ei)
                F[cp].add(ei)
                if delta < 0 and (best_move is None or delta < best_move[0]):
                    best_move = (delta, ei, cp, c)
        if best_move is not None:
            _, ei, cp, c = best_move
            F[cp].remove(ei)
            F[c].add(ei)
            moves_1 += 1
            continue

        # (2) First deterministic 2-arc exchange (e1: cp -> c, e2: c -> cp) strictly reducing Phi
        found_2 = None
        for c in range(k):
            cid_c, comp_c, sources_c, sinks_c = sccs_info[c]
            if cid_c == 1:
                continue
            cand = set()
            for sc in sources_c:
                for ei, (u, v) in enumerate(edges):
                    if comp_c[u] == sc and comp_c[v] != sc:
                        cand.add(ei)
            for sk in sinks_c:
                for ei, (u, v) in enumerate(edges):
                    if comp_c[v] == sk and comp_c[u] != sk:
                        cand.add(ei)
            for e1 in sorted(cand):
                cp = owner[e1]
                if cp == c:
                    continue
                for e2 in sorted(F[c]):
                    F[cp].remove(e1)
                    F[c].add(e1)
                    F[c].remove(e2)
                    F[cp].add(e2)
                    nc = sccs_of_aug(n, edges, F[c])[0]
                    ncp = sccs_of_aug(n, edges, F[cp])[0]
                    delta = (nc - 1 + ncp - 1) - (sccs_info[c][0] - 1 + sccs_info[cp][0] - 1)
                    F[cp].remove(e2)
                    F[c].add(e2)
                    F[c].remove(e1)
                    F[cp].add(e1)
                    if delta < 0:
                        found_2 = (delta, e1, e2, cp, c)
                        break
                if found_2 is not None:
                    break
            if found_2 is not None:
                break
        if found_2 is not None:
            _, e1, e2, cp, c = found_2
            F[cp].remove(e1)
            F[c].add(e1)
            F[c].remove(e2)
            F[cp].add(e2)
            moves_2 += 1
            continue

        return F, phi_0, phi, moves_1, moves_2, pigeonhole_checks, f"STALLED_AT_PHI={phi}"

    return F, phi_0, phi_prev, moves_1, moves_2, pigeonhole_checks, "MAX_ITERS"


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
    nL = len(L_verts)
    edges = []
    for (u_H, v_H, phi) in macro_edges:
        for g in range(m):
            edges.append((L_map[(u_H, coset(g, K_L[u_H]))], nL + R_map[(v_H, coset((g + phi) % m, K_R[v_H]))]))
    return len(L_verts) + len(R_verts), edges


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


def build_group_Q(nG, mul, K1, K2, phis=(0,)):
    def coset(g, K):
        return frozenset(mul(g, k) for k in K)
    L_cs = sorted({coset(g, K1) for g in range(nG)}, key=lambda c: sorted(c))
    R_cs = sorted({coset(g, K2) for g in range(nG)}, key=lambda c: sorted(c))
    L_i = {c: i for i, c in enumerate(L_cs)}
    R_i = {c: i for i, c in enumerate(R_cs)}
    nL = len(L_cs)
    edges = [(L_i[coset(g, K1)], nL + R_i[coset(mul(g, phi), K2)]) for phi in phis for g in range(nG)]
    return len(L_cs) + len(R_cs), edges


def run_case(name, n, edges, k):
    F_init = [set() for _ in range(k)]
    for ei in range(len(edges)):
        F_init[ei % k].add(ei)
    F_out, phi0, phi_end, m1, m2, ph_chk, status = improve_cut_connectivity(n, edges, k, F_init)
    if status == "SOLVED":
        verify_exact_partition(n, edges, F_out)
    sizes = [len(s) for s in F_out]
    print(f"  {name}: Phi {phi0}->{phi_end} ({status}), 1-arc={m1}, 2-arc={m2}, ph_chk={ph_chk}, sizes={sizes}")
    return status


def main():
    print("=" * 78)
    print("W-1976 ROUND 21 PURE-INTEGER VERIFICATION SUITE (G2-03 / neon3)")
    print("Zero floating point. Zero RNG. General Woodall tau=nu strictly OPEN.")
    print("=" * 78)

    # ------------------------------------------------------------------
    # PART 1: Non-proportional & mixed-degree Z_6 macro lifts
    # ------------------------------------------------------------------
    print("\n[PART 1] Monotonic Mixed-Sink Cut Improvement on Non-Proportional Macro Lifts")
    me_23 = [(u, v, (u * v) % 6) for u in range(2) for v in range(3)]
    me_33e = [(u, v, (u * v) % 6) for u in range(3) for v in range(3) if not (u == 2 and v == 2)]
    me_34 = [(u, v, (u * v) % 6) for u in range(3) for v in range(4)]

    part1 = [
        ("K_{2,3}/Z_6 (3,2) [9:4]", *build_macro_Q_Zm(2, 3, me_23, 6, [[0, 2, 4]] * 2, [[0, 3]] * 3), 4),
        ("K_{3,3}-e/Z_6 (2,2) [mixed 6,4,4]", *build_macro_Q_Zm(3, 3, me_33e, 6, [[0, 3]] * 3, [[0, 3]] * 3), 4),
        ("K_{3,3}-e/Z_6 hetero [mixed 6,9,6]", *build_macro_Q_Zm(3, 3, me_33e, 6,
                                                                 [[0, 3], [0, 2, 4], [0, 2, 4]],
                                                                 [[0, 3], [0, 2, 4], [0, 2, 4]]), 6),
        ("K_{3,4}/Z_6 (2,3) [8:9]", *build_macro_Q_Zm(3, 4, me_34, 6, [[0, 3]] * 3, [[0, 2, 4]] * 4), 8),
    ]
    for name, n, ed, k in part1:
        st = run_case(name, n, ed, k)
        assert st == "SOLVED", f"{name} did not reach Phi=0: {st}"

    # ------------------------------------------------------------------
    # PART 2: Non-permuting simple-group A_5 coset incidence (|G|=60)
    # ------------------------------------------------------------------
    print("\n[PART 2] Monotonic Mixed-Sink Cut Improvement on Non-Permuting A_5 Quotients")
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

    part2 = [
        ("A_5 (A4, D3) = (12,6) [mult=3]", *build_group_Q(60, mul_A5, A4, D3), 6),
        ("A_5 (D5, D3) = (10,6) [mult=2]", *build_group_Q(60, mul_A5, D5, D3), 6),
        ("A_5 (D5, V4) = (10,4) [mult=2]", *build_group_Q(60, mul_A5, D5, V4), 4),
        ("A_5 (D3, C5) = (6,5)  [simple]", *build_group_Q(60, mul_A5, D3, C5), 5),
        ("A_5 (C5, V4) = (5,4)  [simple]", *build_group_Q(60, mul_A5, C5, V4), 4),
    ]
    stalled = []
    for name, n, ed, k in part2:
        st = run_case(name, n, ed, k)
        if st != "SOLVED":
            stalled.append((name, st))

    # ------------------------------------------------------------------
    # PART 3: Multi-label non-abelian non-permuting S_4 (4,3) k=2
    # ------------------------------------------------------------------
    print("\n[PART 3] Monotonic Mixed-Sink Cut Improvement on S_4 (4,3) k=2")
    S4 = list(permutations(range(4)))
    idx4 = {p: i for i, p in enumerate(S4)}
    def mul_S4(a, b):
        pa, pb = S4[a], S4[b]
        return idx4[tuple(pa[pb[i]] for i in range(4))]
    C4 = gen_sub_idx(mul_S4, [idx4[(1, 2, 3, 0)]])
    C3 = gen_sub_idx(mul_S4, [idx4[(1, 2, 0, 3)]])
    n_s4, ed_s4 = build_group_Q(24, mul_S4, C4, C3, phis=(0, 1))
    st_s4 = run_case("S_4 (4,3) k=2 [phi=0,1]", n_s4, ed_s4, 6)
    if st_s4 != "SOLVED":
        stalled.append(("S_4 (4,3) k=2 [phi=0,1]", st_s4))

    print("\n" + "=" * 78)
    if stalled:
        print(f"ROUND 21 COMPLETE: {len(part1)+len(part2)+1-len(stalled)}/{len(part1)+len(part2)+1} SOLVED to Phi=0; stalled={stalled}")
    else:
        print(f"ALL {len(part1)+len(part2)+1}/{len(part1)+len(part2)+1} ROUND 21 DETERMINISTIC CUT-CONNECTIVITY CHECKS: PASS (Phi -> 0)")
    print("=" * 78)


if __name__ == "__main__":
    main()
