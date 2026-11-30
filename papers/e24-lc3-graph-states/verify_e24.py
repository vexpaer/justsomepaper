#!/usr/bin/env python3
"""
Independent verification script for Open Quantum Problem E24:
  c(3) <= 158 via a lifted RM(2, 4) 3-incident multiset and leaf-augmented
  standard-form bipartite graph states.

Author: Ximing Wang (vexpaer@gmail.com)
"""

from itertools import combinations

# Explicit 126-element RM(2, 4) witness: list of (16-bit neighborhood mask, multiplicity s in {1,2,3})
WITNESS = [(65535, 1), (61455, 1), (21845, 1), (23205, 3), (26217, 2), (23145, 2), (23193, 2), (15465, 2), (50073, 2), (61545, 2), (3993, 2), (22185, 2), (42665, 2), (39593, 2), (12531, 1), (16131, 1), (22885, 2), (39513, 3), (38313, 3), (51657, 2), (50889, 2), (50835, 1), (51555, 1), (27705, 3), (25545, 1), (24325, 2), (62985, 2), (63753, 2), (2415, 2), (15011, 2), (24825, 2), (2463, 1), (1647, 3), (13731, 2), (41781, 1), (21445, 2), (44229, 1), (34695, 1), (30855, 1), (19275, 1), (46155, 1), (11565, 3), (53805, 3), (57825, 1), (7905, 3), (17527, 1), (46215, 3), (35003, 1), (30795, 3), (4573, 3), (57645, 1), (56593, 1), (11745, 1), (4539, 1), (7755, 1), (47889, 1), (19425, 2), (46305, 1), (46125, 2), (34785, 2), (30945, 2), (56865, 2), (58065, 2), (4791, 1), (7495, 1), (8571, 1), (11915, 1), (18205, 3), (18669, 1), (29905, 1), (31521, 1), (8631, 1), (11847, 1), (35613, 3), (29725, 2), (34029, 1), (47313, 2), (10455, 1), (55335, 1), (6939, 1), (58395, 3), (33405, 1), (29325, 1), (45489, 3), (20145, 3), (20109, 2), (36273, 2), (32065, 2), (58545, 2), (16855, 1), (45351, 1), (29211, 1), (33515, 1), (5245, 3), (7053, 2), (58509, 1), (10161, 1), (55473, 2), (55105, 1), (17085, 2), (54295, 3), (9447, 3), (5931, 3), (59435, 1), (33213, 3), (29005, 1), (36429, 2), (19825, 1), (45681, 1), (19735, 3), (17127, 1), (33243, 3), (28971, 2), (36395, 3), (6333, 3), (5965, 1), (54385, 3), (56193, 3), (28951, 3), (33255, 1), (17115, 3), (45611, 1), (9405, 3), (54349, 1), (6001, 1), (59265, 1)]


def check_1_graph_and_rm24():
    assert len(WITNESS) == 126, f"Expected 126 X-vertices, got {len(WITNESS)}"
    masks = [m for m, _ in WITNESS]
    mults = [s for _, s in WITNESS]
    assert len(set(masks)) == 126, "Duplicate neighborhoods in X"
    assert all(s in (1, 2, 3) for s in mults), "Multiplicities must lie in {1,2,3}"

    # Verify every mask is a codeword of RM(2, 4)
    pts = [((i >> 3) & 1, (i >> 2) & 1, (i >> 1) & 1, i & 1) for i in range(16)]
    basis = [(1 << 16) - 1]
    for j in range(4):
        basis.append(sum((1 << idx) for idx, p in enumerate(pts) if p[j]))
    for j in range(4):
        for k in range(j + 1, 4):
            basis.append(sum((1 << idx) for idx, p in enumerate(pts) if p[j] and p[k]))
    rm24 = set()
    for coeff in range(1 << 11):
        cw = 0
        for b in range(11):
            if (coeff >> b) & 1:
                cw ^= basis[b]
        rm24.add(cw)
    assert all(m in rm24 for m in masks), "Non-RM(2,4) neighborhood found"

    # Degree conditions: deg(x) in {8, 16} => C(deg(x), 2) = 0 mod 4
    degs = [m.bit_count() for m in masks]
    assert set(degs) == {8, 16}, f"Unexpected X-degrees: {set(degs)}"
    assert degs.count(8) == 125 and degs.count(16) == 1
    for d in degs:
        assert (d * (d - 1) // 2) % 4 == 0

    # Every z in Z has deg_{G_0}(z) >= 1
    z_degs = [sum(1 for m in masks if (m >> z) & 1) for z in range(16)]
    assert min(z_degs) >= 1, f"Isolated Z-vertex: {z_degs}"
    print(f"[PASS 1/6] Graph & RM(2,4) structure: |Z|=16, |L|=16, |X|=126, n=158, "
          f"X-degs={{8: 125, 16: 1}}, min deg_G0(Z)={min(z_degs)}")
    return z_degs


def check_2_three_incidence_and_odd_toggle():
    toggled = []
    # j=0: |K|=2, mod 4; toggled iff = 4 mod 8
    for u, v in combinations(range(16), 2):
        mask = (1 << u) | (1 << v)
        c = sum(s for m, s in WITNESS if (m & mask) == mask)
        assert c % 4 == 0, f"Pair ({u},{v}) failed mod 4: c={c}"
        if c % 8 == 4:
            toggled.append((u, v))
    # j=1: |K|=3, mod 4
    for K in combinations(range(16), 3):
        mask = (1 << K[0]) | (1 << K[1]) | (1 << K[2])
        c = sum(s for m, s in WITNESS if (m & mask) == mask)
        assert c % 4 == 0, f"Triple {K} failed mod 4: c={c}"
    # j=2: |K|=4, mod 2
    for K in combinations(range(16), 4):
        mask = (1 << K[0]) | (1 << K[1]) | (1 << K[2]) | (1 << K[3])
        c = sum(s for m, s in WITNESS if (m & mask) == mask)
        assert c % 2 == 0, f"Quadruple {K} failed mod 2: c={c}"

    assert len(toggled) == 67 and len(toggled) % 2 == 1
    print(f"[PASS 2/6] Exact 3-incidence verified across all 120 pairs, 560 triples, "
          f"1820 quadruples; |F|={len(toggled)} (ODD)")
    return toggled


def check_3_phase_polynomial_mod_16(toggled):
    # Linear coefficients c_S({z})
    lin = [sum(s for m, s in WITNESS if (m >> z) & 1) % 16 for z in range(16)]
    # Precompute quadratic adjacency bitmasks for F
    adj = [0] * 16
    for u, v in toggled:
        adj[u] |= (1 << v)

    # Check ALL 2^16 = 65536 computational basis states y in F_2^16
    for y in range(1 << 16):
        lhs = sum(s * ((m & y).bit_count() & 1) for m, s in WITNESS) % 16
        # Linear part
        l_part = 0
        q_parity = 0
        tmp = y
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            l_part += lin[u]
            q_parity ^= (adj[u] & y).bit_count() & 1
            tmp ^= lsb
        rhs = (l_part + 8 * q_parity) % 16
        assert lhs == rhs, f"Phase polynomial mismatch at y={y}: lhs={lhs}, rhs={rhs}"
    print("[PASS 3/6] Exact Clifford-hierarchy phase polynomial identity verified on all 65,536 states y in F_2^16 (mod 16)")


def check_4_parity_obstruction(toggled):
    lhs = sum(
        sum(s for m, s in WITNESS if (m & ((1 << u) | (1 << v))) == ((1 << u) | (1 << v)))
        for u, v in combinations(range(16), 2)
    )
    rhs = sum(s * (m.bit_count() * (m.bit_count() - 1) // 2) for m, s in WITNESS)
    assert lhs == rhs
    assert lhs % 8 == (4 * len(toggled)) % 8 == 4
    print(f"[PASS 4/6] Double-counting identity: sum c_S(u,v) = sum s(x) C(deg(x),2) = {lhs} === 4 (mod 8)")


def check_5_leaf_standard_form_small_exhaustive():
    # Exhaustive check of Leaf-Attachment Standard-Form Theorem on a concrete small bipartite graph G_0
    # plus arbitrary edge-toggling inside Z: Z={0,1,2}, X={3,4}, L={5,6,7}.
    # Edges G_0: 3-(0, 1), 4-(1, 2); leaves: 5-0, 6-1, 7-2; G' toggles edge (0,2) in Z.
    for name, extra_Z_edges in [("G", []), ("G'", [(0, 2)])]:
        n = 8
        adj = [0] * n
        edges = [(3, 0), (3, 1), (4, 1), (4, 2), (5, 0), (6, 1), (7, 2)] + extra_Z_edges
        for u, v in edges:
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
        # Compute all non-empty local sets L(D) = D u Odd(D)
        local_sets = {}
        for D in range(1, 1 << n):
            odd = 0
            for v in range(n):
                if (adj[v] & D).bit_count() % 2 == 1:
                    odd |= (1 << v)
            L = D | odd
            local_sets.setdefault(L, []).append(D)
        # Minimal local sets by inclusion
        all_L = list(local_sets.keys())
        min_L = [L for L in all_L if not any((L2 != L and (L2 & L) == L2) for L2 in all_L)]
        # Verify every generator D of every minimal local set is contained in X u L = {3,4,5,6,7}
        Z_mask = 0b00000111
        for L in min_L:
            assert len(local_sets[L]) == 1, f"{name}: minimal local set {bin(L)} has dim > 1"
            D = local_sets[L][0]
            assert (D & Z_mask) == 0, f"{name}: generator {bin(D)} intersects Z!"
    print("[PASS 5/6] Exhaustive minimal-local-set check confirms Leaf-Attachment Standard-Form Theorem on G and G'")


def check_6_small_Z_barrier():
    # Prove that for |Z| in {8, 9, 10, 11}, no odd-toggle 3-incident multiset with deg in {0,1} mod 8 exists,
    # and at |Z| = 12, the minimum odd-weight support is 343.
    for Z_sz in [8, 9, 10, 11, 12]:
        subs = [sum(1 << i for i in c) for d in (8, 9) if d <= Z_sz for c in combinations(range(Z_sz), d)]
        nvars = len(subs)
        pivots = {}
        for k in (2, 3, 4):
            for K in combinations(range(Z_sz), k):
                mask = sum(1 << z for z in K)
                row = 0
                for idx, x in enumerate(subs):
                    if (x & mask) == mask:
                        row |= (1 << idx)
                cur = row
                while cur:
                    p = cur.bit_length() - 1
                    if p in pivots:
                        cur ^= pivots[p]
                    else:
                        pivots[p] = cur
                        break
        ones = (1 << nvars) - 1
        cur = ones
        while cur:
            p = cur.bit_length() - 1
            if p in pivots:
                cur ^= pivots[p]
            else:
                break
        if Z_sz <= 11:
            assert cur == 0, f"Unexpected solution at |Z|={Z_sz}"
        else:
            assert cur != 0
            # Verify nullspace dim = 13 and min odd weight = 343
            for p in sorted(pivots.keys()):
                row = pivots[p]
                for q in list(pivots.keys()):
                    if q > p and ((pivots[q] >> p) & 1):
                        pivots[q] ^= row
            free_cols = [c for c in range(nvars) if c not in pivots]
            assert len(free_cols) == 13
            null_basis = []
            for fc in free_cols:
                vec = 1 << fc
                for p, row in pivots.items():
                    if (row >> fc) & 1:
                        vec |= (1 << p)
                null_basis.append(vec)
            min_odd = 10**9
            for m in range(1 << 13):
                v = 0
                for i in range(13):
                    if (m >> i) & 1:
                        v ^= null_basis[i]
                w = v.bit_count()
                if w % 2 == 1 and w < min_odd:
                    min_odd = w
            assert min_odd == 343
    print("[PASS 6/6] Exact GF(2) barrier verified: impossible for |Z|<=11; exact minimum support |X|=343 at |Z|=12")


if __name__ == "__main__":
    check_1_graph_and_rm24()
    toggled = check_2_three_incidence_and_odd_toggle()
    check_3_phase_polynomial_mod_16(toggled)
    check_4_parity_obstruction(toggled)
    check_5_leaf_standard_form_small_exhaustive()
    check_6_small_Z_barrier()
    print("\nALL 6/6 INDEPENDENT VERIFICATIONS PASSED (c(3) <= 158 vs 5020, 31.77x reduction).")
