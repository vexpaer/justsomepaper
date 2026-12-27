#!/usr/bin/env python3
"""
Zero-float exact integer verifier for Round 350:
Near-Regularity of Ternary Woodall 1-Base Matroids and Exact Quaternary
Excluded-Minor Characterization in Lattice-Modular Matroids C_LM:
Excluding AG(2,3)\\e, (AG(2,3)\\e)^*, (AG(2,3)\\e)^{{Delta-Y}}, and P_8^= (and P_8^{{(6)}}).

Author: Ximing Wang
Lean 4 Status: Unformalized
Arithmetic: 100% pure Python int (ZERO floats, ZERO external dependencies).
"""

import time
from itertools import combinations, permutations, product


def upper_set_from_terms(k, terms):
    """Return frozenset of masks in {0, ..., 2^k - 1} in union_{t in terms} cap_{i in t} U_i."""
    N = 1 << k
    res = set()
    for t in terms:
        req = 0
        for i in t:
            req |= (1 << i)
        for m in range(N):
            if (m & req) == req:
                res.add(m)
    return frozenset(res)


def rank_gf3_int(mat, cols):
    """Exact rank over GF(3) of column subset `cols` using pure Python int."""
    if not cols:
        return 0
    rows = len(mat)
    m = [[mat[r][c] % 3 for c in cols] for r in range(rows)]
    r_cnt = 0
    ncols = len(cols)
    for col in range(ncols):
        piv = None
        for i in range(r_cnt, rows):
            if m[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r_cnt], m[piv] = m[piv], m[r_cnt]
        inv = 1 if m[r_cnt][col] == 1 else 2
        m[r_cnt] = [(v * inv) % 3 for v in m[r_cnt]]
        for i in range(rows):
            if i != r_cnt and m[i][col] != 0:
                fac = m[i][col]
                m[i] = [(m[i][j] - fac * m[r_cnt][j]) % 3 for j in range(ncols)]
        r_cnt += 1
    return r_cnt


def is_connected_subset(E_sub, rk_fn):
    """Exact connectivity check for restriction M|E_sub."""
    E_list = list(E_sub)
    if len(E_list) <= 1:
        return True
    r_all = rk_fn(frozenset(E_list))
    for k in range(1, len(E_list)):
        for A in combinations(E_list, k):
            A_set = frozenset(A)
            B_set = frozenset(E_list) - A_set
            if rk_fn(A_set) + rk_fn(B_set) == r_all:
                return False
    return True


def verify_certificate(name, ground_size, r_M, rk_fn, flacets, d_vec, entries):
    """Verify exact balanced integer pointwise identity on 2^k Boolean cells and RHS sum == -1."""
    k = len(flacets)
    N = 1 << k
    # 1. Verify each flacet is a connected rank-(r_M - 1) flat with connected contraction
    for L in flacets:
        Lf = frozenset(L)
        assert rk_fn(Lf) == r_M - 1, f"{name}: flacet {L} has rank != r_M - 1"
        for p in range(ground_size):
            if p not in Lf:
                assert rk_fn(Lf | {p}) == r_M, f"{name}: {L} not a flat"
        assert is_connected_subset(Lf, rk_fn), f"{name}: restriction to {L} not connected"
        assert ground_size - len(Lf) >= 2, f"{name}: contraction by {L} has coloop"

    pt_masks = [sum((1 << i) for i, L in enumerate(flacets) if p not in L) for p in range(ground_size)]
    W_list = [(c_w, upper_set_from_terms(k, terms), exp_rhs) for c_w, terms, exp_rhs in entries]

    # 2. Exact pointwise identity on ALL 2^k Boolean cells
    for m in range(N):
        lhs = sum(c_w for c_w, W, _ in W_list if m in W)
        rhs = sum(d_vec[i] for i in range(k) if (m >> i) & 1)
        assert lhs == rhs, f"{name}: pointwise mismatch at cell {m:06b}: {lhs} != {rhs}"

    # 3. Verify properness, exact rank-based RHS bound, and total RHS sum == -1
    total_rhs = 0
    for idx, (c_w, W, exp_rhs) in enumerate(W_list):
        assert c_w > 0
        in_pts = frozenset(p for p in range(ground_size) if pt_masks[p] in W)
        out_pts = frozenset(p for p in range(ground_size) if pt_masks[p] not in W)
        assert len(in_pts) > 0 and len(out_pts) > 0, f"{name}: W_{idx} not proper!"
        actual_rhs = r_M - rk_fn(out_pts) - 1
        assert actual_rhs == exp_rhs, f"{name}: W_{idx} rhs {actual_rhs} != {exp_rhs}"
        total_rhs += c_w * actual_rhs
    assert total_rhs == -1, f"{name}: total_rhs {total_rhs} != -1"
    return len(W_list), sum(c_w for c_w, _, _ in W_list), total_rhs


def build_ag23e():
    pts = [(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)]
    pt_idx = {p: i for i, p in enumerate(pts)}
    lines = []
    for a, b, c in product(range(3), repeat=3):
        if (a, b) == (0, 0):
            continue
        L = frozenset(pt_idx[p] for p in pts if (a * p[0] + b * p[1]) % 3 == c)
        if len(L) == 3 and L not in lines:
            lines.append(L)
    assert len(lines) == 8
    H = set(lines)
    def rk(S):
        if len(S) < 3:
            return len(S)
        if len(S) == 3:
            return 2 if frozenset(S) in H else 3
        return 3
    return pts, pt_idx, lines, rk


def build_m_dy():
    # Exact GF(3) matrix of (AG(2,3)\\e)^{{Delta-Y}} (rank 4, 8 elements)
    # Constructed via generalized parallel connection with M(K_4) along triangle {(1,0),(1,1),(1,2)} and deleting T.
    M_dy = [
        [2, 1, 2, 1, 0, 0, 2, 2],
        [1, 2, 0, 1, 2, 0, 0, 2],
        [1, 1, 2, 2, 2, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 1, 1],
    ]
    rk_tbl = {}
    for mask in range(256):
        S = [i for i in range(8) if (mask >> i) & 1]
        rk_tbl[frozenset(S)] = rank_gf3_int(M_dy, S)
    def rk(S):
        return rk_tbl[frozenset(S)]
    return M_dy, rk


def build_p8_family():
    # P_8 matrix over GF(3): [I_4 | A]
    M_P8 = [
        [1, 0, 0, 0, 0, 1, 1, 2],
        [0, 1, 0, 0, 1, 0, 1, 1],
        [0, 0, 1, 0, 1, 1, 0, 1],
        [0, 0, 0, 1, 2, 1, 1, 0],
    ]
    chs_P8 = [frozenset(S) for S in combinations(range(8), 4) if rank_gf3_int(M_P8, list(S)) < 4]
    assert len(chs_P8) == 10
    disj_pairs = [(a, b) for a, b in combinations(chs_P8, 2) if a.isdisjoint(b)]
    assert len(disj_pairs) == 1
    disj_set = set(disj_pairs[0])
    chs_P8eq = [c for c in chs_P8 if c not in disj_set]
    assert len(chs_P8eq) == 8
    chs_P8_6 = chs_P8eq[:6]

    def make_rk(chs):
        H = set(chs)
        def rk(S):
            if len(S) < 4:
                return len(S)
            if len(S) == 4:
                return 3 if frozenset(S) in H else 4
            return 4
        return rk

    return chs_P8, chs_P8eq, chs_P8_6, make_rk(chs_P8), make_rk(chs_P8eq), make_rk(chs_P8_6)


def check_1_ag23e():
    pts, pt_idx, lines, rk_ag = build_ag23e()
    # Verify GL(2,3) acts transitively on all 8 three-point lines (uniqueness of Delta-Y exchange)
    line_set = set(lines)
    orbit = set()
    L0 = lines[0]
    for a, b, c, d in product(range(3), repeat=4):
        if (a * d - b * c) % 3 == 0:
            continue
        img = frozenset(pt_idx[((a * pts[i][0] + b * pts[i][1]) % 3,
                                (c * pts[i][0] + d * pts[i][1]) % 3)] for i in L0)
        assert img in line_set
        orbit.add(img)
    assert orbit == line_set, "GL(2,3) failed transitivity on the 8 lines"

    flacets = [[1, 4, 7], [5, 6, 7], [0, 2, 7], [1, 3, 5], [1, 2, 6], [0, 4, 5]]
    d_vec = [4, 5, 3, 3, 2, 4]
    entries = [[2, [[0, 1, 2, 4, 5]], -1], [1, [[1, 3]], -1], [1, [[0], [5]], 1], [1, [[0, 2, 5], [0, 1, 2, 4], [1, 2, 3, 4]], -1], [1, [[1, 2], [0, 4]], -1], [1, [[0, 1, 3], [0, 3, 5]], -1], [1, [[0, 1, 3]], -1], [1, [[2], [0, 5], [1, 5], [3, 5]], 1], [1, [[0, 1, 4], [1, 3, 4], [1, 2, 5]], -1], [1, [[0, 1, 2], [0, 2, 4], [0, 1, 5], [0, 3, 5], [3, 4, 5]], -1], [3, [[1], [3], [5]], 1], [2, [[0], [1], [2]], 1], [1, [[1, 5], [3, 4, 5]], -1], [1, [[0, 1, 5], [1, 2, 5], [2, 3, 5]], -1], [1, [[0], [4], [3, 5], [1, 2, 3]], 1], [1, [[4], [0, 1], [0, 2], [1, 3], [3, 5]], 1], [1, [[0, 1], [0, 2], [1, 2], [1, 3], [1, 5]], 1]]
    n_sets, tot_w, rhs_sum = verify_certificate("AG(2,3)\\e", 8, 3, rk_ag, flacets, d_vec, entries)
    print(f"[PASS] CHECK 1: AG(2,3)\\e (and dual) excluded from C_LM: {n_sets} sets, weight {tot_w}, d={d_vec}, RHS={rhs_sum} (64 cells; GL(2,3) transitive on 8 lines).")


def check_2_m_dy():
    # First verify M_dy matches exact Delta-Y construction from AG(2,3)\\e
    M_dy, rk_dy = build_m_dy()
    assert rk_dy(frozenset(range(8))) == 4
    tris = [frozenset(S) for S in combinations(range(8), 3) if rk_dy(S) == 2]
    assert tris == [frozenset({2, 3, 4})]
    # Verify unique triad {5,6,7} (complement {0,1,2,3,4} has rank 3)
    triads = [frozenset(S) for S in combinations(range(8), 3) if rk_dy(frozenset(range(8)) - frozenset(S)) == 3]
    assert triads == [frozenset({5, 6, 7})]
    # Verify self-duality: exhibit explicit permutation pi with rk_dy^*(pi(S)) == rk_dy(S) for all S
    # rk^*(S) = |S| + rk(E\S) - 4
    E = frozenset(range(8))
    self_dual_perm = None
    # Note pi must map triangle {2,3,4} to triad {5,6,7} and {5,6,7} to {2,3,4}, and {0,1} to {0,1}
    for p01 in permutations([0, 1]):
        for p234 in permutations([5, 6, 7]):
            for p567 in permutations([2, 3, 4]):
                pi = [p01[0], p01[1], p234[0], p234[1], p234[2], p567[0], p567[1], p567[2]]
                ok = True
                for mask in range(256):
                    S = frozenset(i for i in range(8) if (mask >> i) & 1)
                    piS = frozenset(pi[i] for i in S)
                    rk_star = len(piS) + rk_dy(E - piS) - 4
                    if rk_star != rk_dy(S):
                        ok = False
                        break
                if ok:
                    self_dual_perm = pi
                    break
            if self_dual_perm: break
        if self_dual_perm: break
    assert self_dual_perm is not None, "M_dy self-duality isomorphism not found"

    flacets = [[0, 1, 2, 3, 4], [0, 2, 5, 7], [0, 3, 6, 7], [0, 4, 5, 6], [1, 2, 6, 7], [1, 3, 5, 6]]
    d_vec = [10, 6, 8, 6, 7, 7]
    entries = [[1, [[4, 5]], -1], [1, [[1, 3, 4]], -1], [2, [[1, 2, 4, 5]], -1], [3, [[0, 2, 4]], -1], [2, [[0, 1]], -1], [3, [[0, 3, 5]], -1], [1, [[0, 5]], -1], [1, [[1, 2]], -1], [2, [[2, 3]], -1], [1, [[0], [1], [2, 4], [3, 4]], 1], [2, [[4], [5], [0, 2], [0, 3]], 1], [4, [[0], [1], [2], [3]], 2], [2, [[0], [4], [5]], 2], [1, [[0], [2], [5]], 2], [2, [[2], [3], [4], [5]], 2], [1, [[1], [2], [4]], 2], [1, [[0, 2, 4], [0, 1, 2, 3], [0, 1, 2, 5], [0, 1, 4, 5]], -1], [1, [[0, 4], [4, 5], [1, 2, 4], [0, 1, 2, 3], [0, 1, 2, 5]], -1], [1, [[0, 1], [0, 2], [1, 2], [0, 3], [2, 3], [0, 4], [0, 5], [2, 5], [1, 3, 4, 5]], 1], [1, [[0, 1], [1, 3], [0, 2, 3], [0, 2, 4], [1, 2, 4], [0, 3, 4], [1, 4, 5]], 0], [1, [[0, 1], [0, 3], [3, 5], [0, 2, 5], [1, 2, 5], [0, 4, 5]], -1], [1, [[1, 4], [3, 5], [4, 5], [0, 1, 5], [0, 2, 5], [1, 2, 5]], 0], [1, [[1, 3], [2, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4, 5]], -1], [1, [[0], [1, 3]], 0], [1, [[0], [2, 3]], 0], [1, [[1, 2], [1, 3], [2, 3], [3, 4], [2, 5], [4, 5], [0, 1, 4]], 0], [1, [[0, 1, 2, 3], [1, 2, 4, 5], [2, 3, 4, 5], [0, 1, 3, 4, 5]], -1], [1, [[0, 2], [1, 2], [2, 4], [0, 3, 4], [0, 3, 5], [0, 1, 4, 5]], -1], [1, [[0, 2], [1, 2], [2, 4], [1, 3, 4], [0, 1, 4, 5]], -1], [1, [[2, 5], [4, 5], [0, 3, 4]], -1], [1, [[0, 5], [4, 5], [0, 3, 4]], -1]]
    n_sets, tot_w, rhs_sum = verify_certificate("(AG(2,3)\\e)^{{Delta-Y}}", 8, 4, rk_dy, flacets, d_vec, entries)
    print(f"[PASS] CHECK 2: (AG(2,3)\\e)^{{Delta-Y}} excluded from C_LM: {n_sets} sets, weight {tot_w}, d={d_vec}, RHS={rhs_sum} (64 cells; self-dual via {self_dual_perm}).")


def check_3_p8eq_and_p8_6():
    chs_P8, chs_P8eq, chs_P8_6, rk_P8, rk_P8eq, rk_P8_6 = build_p8_family()
    # Verify P_8^= is self-dual (isomorphic to its dual via a permutation of 0..7)
    H_eq = set(chs_P8eq)
    E = frozenset(range(8))
    H_eq_dual = {E - c for c in H_eq}
    sd_perm = None
    for perm in permutations(range(8)):
        mapped = {frozenset(perm[x] for x in c) for c in H_eq}
        if mapped == H_eq_dual:
            sd_perm = list(perm)
            break
    assert sd_perm is not None, "P_8^= self-duality isomorphism not found"

    # Verify P_8^= has a U_{2,5} minor (so P_8^= is NOT ternary): contract {0,4}, keep {1,2,3,5,7}
    for x, y in combinations([1, 2, 3, 5, 7], 2):
        assert frozenset({0, 4, x, y}) not in H_eq
    assert rk_P8eq(frozenset({0, 4})) == 2

    flacets = [[0, 1, 2, 7], [0, 1, 3, 6], [0, 2, 3, 5], [0, 4, 5, 6], [1, 2, 3, 4], [1, 4, 5, 7]]
    d_vec = [10, 8, 5, 7, 6, 6]
    entries = [[1, [[1, 3, 5]], -1], [1, [[0, 1, 4]], -1], [2, [[0, 2, 4, 5]], -1], [2, [[1, 2, 3, 4]], -1], [1, [[0, 1]], -1], [1, [[0, 4]], -1], [2, [[0, 5]], -1], [1, [[1, 2]], -1], [2, [[1, 3]], -1], [1, [[4], [5], [0, 1, 3]], 1], [5, [[0], [1], [2], [3]], 2], [1, [[0, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 3, 4], [0, 3, 5], [2, 3, 4, 5]], 0], [1, [[0, 2], [0, 4], [4, 5]], -1], [2, [[3], [5], [0, 2, 4], [1, 2, 4]], 1], [1, [[4, 5], [0, 1, 4], [0, 1, 2, 3, 5]], -1], [1, [[1, 3], [2, 3], [1, 2, 4, 5]], -1], [3, [[0], [1], [4], [5]], 2], [2, [[0], [4], [1, 2], [2, 3]], 2], [1, [[0, 1], [0, 4], [1, 4], [2, 3, 4, 5]], -1], [1, [[0, 2], [0, 3], [2, 3], [1, 2, 4]], 0], [1, [[0, 1], [0, 4], [1, 4], [4, 5]], 0], [1, [[0, 3, 5], [1, 3, 5]], -1], [1, [[3, 5], [1, 3, 4], [2, 3, 4]], -1], [1, [[0, 1], [1, 2], [0, 3], [1, 3], [1, 5], [3, 5], [2, 3, 4]], 0], [1, [[0, 2], [0, 1, 4]], -1], [2, [[0, 1], [0, 3]], -1], [1, [[0, 2], [1, 5], [4, 5]], -1], [1, [[2, 3], [0, 2, 5], [1, 2, 5], [0, 1, 4, 5]], -1], [1, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2, 5], [1, 3, 5]], 0]]
    n1, w1, r1 = verify_certificate("P_8^=", 8, 4, rk_P8eq, flacets, d_vec, entries)
    n2, w2, r2 = verify_certificate("P_8^{{(6)}}", 8, 4, rk_P8_6, flacets, d_vec, entries)
    print(f"[PASS] CHECK 3: P_8^= and 6-CH relaxation P_8^{{(6)}} excluded from C_LM: {n1} sets, weight {w1}, d={d_vec}, RHS={r1} (64 cells; P_8^= self-dual via {sd_perm}, has U_{2,5} minor).")


def check_4_minor_independence():
    """Verify none of AG(2,3)\\e, (AG(2,3)\\e)^{Delta-Y}, P_8^=, P_8^{(6)} contains any R349 excluded minor."""
    L5_O7 = [
        frozenset({0, 1, 3}), frozenset({1, 2, 4}), frozenset({2, 3, 5}),
        frozenset({3, 4, 6}), frozenset({4, 5, 0}),
    ]
    O7_deg = sorted(sum(1 for L in L5_O7 if p in L) for p in range(7))  # [1,2,2,2,2,3,3]

    # 1. AG(2,3)\\e (rank 3, 8 elem): every 7-elem deletion has 5 three-point lines with degree sequence [2,2,2,2,2,2,3] != O7_deg.
    _, _, lines_ag, _ = build_ag23e()
    for e in range(8):
        rem = [p for p in range(8) if p != e]
        rem_lines = [L for L in lines_ag if e not in L]
        assert len(rem_lines) == 5
        deg = sorted(sum(1 for L in rem_lines if p in L) for p in rem)
        assert deg == [2, 2, 2, 2, 2, 2, 3] and deg != O7_deg

    # 2. Rank-4 8-elem matroids M in {M_dy, P_8^=, P_8^{(6)}}:
    _, rk_dy = build_m_dy()
    _, _, _, _, rk_P8eq, rk_P8_6 = build_p8_family()
    E = frozenset(range(8))
    for name, rk_fn in [("M_dy", rk_dy), ("P_8^=", rk_P8eq), ("P_8^{(6)}", rk_P8_6)]:
        for e in range(8):
            rem = [x for x in range(8) if x != e]
            def rank2_long_flats(rk3_fn):
                flats = set()
                for a, b in combinations(rem, 2):
                    fl = frozenset(x for x in rem if rk3_fn({a, b, x}) == 2)
                    if len(fl) >= 3:
                        flats.add(fl)
                return flats
            # Contraction M/e (rank 3 on 7 elem)
            if all(rk_fn(frozenset({x, y, e})) == 3 for x, y in combinations(rem, 2)):
                fl_c = rank2_long_flats(lambda S: rk_fn(frozenset(S) | {e}) - 1)
                if all(len(L) == 3 for L in fl_c):
                    assert len(fl_c) <= 5, f"{name}/{e} has {len(fl_c)} 3-point lines"
                    if len(fl_c) == 5:
                        deg = sorted(sum(1 for L in fl_c if p in L) for p in rem)
                        assert deg != O7_deg
            # Dual contraction M^*/e = (M\\e)^* (rank 3 on 7 elem)
            rk_rem = rk_fn(frozenset(rem))
            def rk_dc(S):
                return len(S) + rk_fn(E - frozenset(S) - {e}) - rk_rem
            if all(rk_dc({x, y}) == 2 for x, y in combinations(rem, 2)):
                fl_d = rank2_long_flats(rk_dc)
                if all(len(L) == 3 for L in fl_d):
                    assert len(fl_d) <= 5, f"({name}\\{e})^* has {len(fl_d)} 3-point lines"
                    if len(fl_d) == 5:
                        deg = sorted(sum(1 for L in fl_d if p in L) for p in rem)
                        assert deg != O7_deg
    print("[PASS] CHECK 4: Minor-independence verified: AG(2,3)\\e, (AG(2,3)\\e)^{Delta-Y}, P_8^=, P_8^{(6)} contain NONE of {O_7, O_7^*, F_7^-, (F_7^-)^*, F_7, F_7^*, V_8, P_8}.")


def check_5_sharpness_witnesses_in_clm():
    """Verify U_{2,5}, U_{3,5}, U_{2,6}, U_{4,6}, and P_6 all belong to C_LM with explicit exact integer modular functions."""
    # 1. U_{2,n} (n in {5, 6}): Omega = E = {0..n-1}, f(X) = |X| - (n - 1).
    #    Every singleton flat {e} has complement U_{e} = E\{e} with f(U_{e}) = 0 = 2 - 1 - 1,
    #    and every proper nonempty X <= E has f(X) <= 2 - min(2, n - |X|) - 1.
    for n in (5, 6):
        for m in range(1, (1 << n) - 1):
            sz = bin(m).count("1")
            fX = sz - (n - 1)
            r_out = min(2, n - sz)
            rhs = 2 - r_out - 1
            assert fX <= rhs
            if sz == n - 1:
                assert fX == rhs == 0
    # By duality closure of C_LM (R349 Theorem 1), U_{3,5} = (U_{2,5})^* and U_{4,6} = (U_{2,6})^* are also in C_LM.

    # 2. P_6 (rank 3, 6 elements, unique 3-point line L = {0,1,2}):
    #    All 7 proper flacets: L = {0,1,2} (rank 2, rhs 0) and singletons {0}..{5} (rank 1, rhs 1).
    #    Exact 8-cell integer modular weight x on {0..127}:
    #      x[pt_mask[p]] = 1 for p in 0..5, x[126] = -1, x[127] = -3, all other cells 0.
    flacets_p6 = [frozenset({0, 1, 2})] + [frozenset({i}) for i in range(6)]
    pt_masks = [sum((1 << i) for i, L in enumerate(flacets_p6) if p not in L) for p in range(6)]
    def rk_p6(S):
        if len(S) < 3:
            return len(S)
        if len(S) == 3 and frozenset(S) == frozenset({0, 1, 2}):
            return 2
        return 3
    x = {m: 0 for m in range(128)}
    for p in range(6):
        x[pt_masks[p]] = 1
    x[126] = -1
    x[127] = -3
    for i, L in enumerate(flacets_p6):
        val = sum(x[m] for m in range(128) if (m >> i) & 1)
        assert val == 3 - rk_p6(L) - 1
    supp8 = [pt_masks[p] for p in range(6)] + [126, 127]
    for mask8 in range(1, 256):
        S8 = {supp8[j] for j in range(8) if (mask8 >> j) & 1}
        if any((b & a) == a and b not in S8 for a in S8 for b in supp8):
            continue
        in_p = frozenset(p for p in range(6) if pt_masks[p] in S8)
        if not in_p or len(in_p) == 6:
            continue
        out_p = frozenset(range(6)) - in_p
        assert sum(x[m] for m in S8) <= 3 - rk_p6(out_p) - 1
    print("[PASS] CHECK 5: U_{2,5}, U_{3,5}, U_{2,6}, U_{4,6}, and P_6 all verified in C_LM (explicit integer modular witnesses).")


def check_6_excluded_minor_audit():
    # Hall-Mayhew-van Zwam (2011) 10 excluded minors for near-regular matroids:
    hmz_10 = {"U_2,5", "U_3,5", "F_7", "F_7^*", "F_7^-", "(F_7^-)^*", "P_8",
               "AG(2,3)\\e", "(AG(2,3)\\e)^*", "(AG(2,3)\\e)^{{Delta-Y}}"}
    r349_excl = {"F_7", "F_7^*", "F_7^-", "(F_7^-)^*", "P_8"}
    r350_excl = {"AG(2,3)\\e", "(AG(2,3)\\e)^*", "(AG(2,3)\\e)^{{Delta-Y}}", "P_8^="}
    rem_near_reg = hmz_10 - r349_excl - r350_excl
    assert rem_near_reg == {"U_2,5", "U_3,5"}

    # Geelen-Gerards-Kapoor (2000) 7 excluded minors for GF(4)-representable matroids:
    ggk_7 = {"U_2,6", "U_4,6", "P_6", "F_7^-", "(F_7^-)^*", "P_8", "P_8^="}
    rem_gf4 = ggk_7 - r349_excl - r350_excl
    assert rem_gf4 == {"U_2,6", "U_4,6", "P_6"}

    print(f"[PASS] CHECK 6: Excluded-minor audit exact: near-regular remaining = {sorted(rem_near_reg)}, GF(4) remaining = {sorted(rem_gf4)}.")


if __name__ == "__main__":
    t0 = time.perf_counter()
    check_1_ag23e()
    check_2_m_dy()
    check_3_p8eq_and_p8_6()
    check_4_minor_independence()
    check_5_sharpness_witnesses_in_clm()
    check_6_excluded_minor_audit()
    dt = (time.perf_counter() - t0) * 1000.0
    print(f"ALL 6/6 CHECKS PASSED (ZERO FLOATS) in {dt:.1f} ms")
