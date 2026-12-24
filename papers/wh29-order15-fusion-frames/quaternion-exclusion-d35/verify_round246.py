#!/usr/bin/env python3
"""
Round 246 Strict Verifier:
Joint-Parity Eigenspace Rigidity, Interval-Certified Exclusion of All Q8 Subgroups,
and Unconditional Sylow-2 Abelianity at d = 35.

Verification standards:
- 100% pure Python + exact int + 100-digit outward-rounded mpmath.iv interval arithmetic.
- ZERO float(), complex(), float literals, numpy, scipy, math, cmath, random.
- Self-AST audit executed at runtime.
"""

import ast
import os
import mpmath as mp

# Configure 100-digit outward-rounded interval arithmetic
mp.iv.dps = 100


# ============================================================================
# 0. Self-AST Audit (ZERO floats, ZERO forbidden modules)
# ============================================================================
def run_self_ast_audit() -> None:
    forbidden_modules = {"numpy", "scipy", "math", "cmath", "random"}
    forbidden_calls = {"float", "complex"}
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as f:
        source = f.read()
    tree = ast.parse(source, filename=src_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import-from: {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                raise AssertionError(f"Forbidden call: {node.func.id}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise AssertionError(f"Forbidden numeric literal: {node.value!r}")
    print("[PASS] Self-AST audit: 0 forbidden imports, 0 float/complex calls, 0 float/complex literals.")


# ============================================================================
# 1. Exact Modular Matrix Arithmetic for SL(2, Z/nZ)
# ============================================================================
def mat2_mul(A, B, n):
    return (
        ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % n, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % n),
        ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % n, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % n),
    )


def mat2_inv(A, n):
    # For det(A) = 1 mod n
    return ((A[1][1] % n, (-A[0][1]) % n), ((-A[1][0]) % n, A[0][0] % n))


def mat2_pow(A, e, n):
    res = ((1, 0), (0, 1))
    base = A
    k = e
    while k > 0:
        if k & 1:
            res = mat2_mul(res, base, n)
        base = mat2_mul(base, base, n)
        k >>= 1
    return res


def mat2_conj(h, A, n):
    return mat2_mul(mat2_mul(h, A, n), mat2_inv(h, n), n)


def sl2_elements(p):
    elems = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        elems.append(((a, b), (c, d)))
    return elems


def gen_subgroup(gens, n):
    I2 = ((1, 0), (0, 1))
    S = {I2}
    queue = [I2]
    while queue:
        x = queue.pop()
        for g in gens:
            y = mat2_mul(x, g, n)
            if y not in S:
                S.add(y)
                queue.append(y)
    return frozenset(S)


def gen_product_subgroup(gens, n1, n2):
    I = (((1, 0), (0, 1)), ((1, 0), (0, 1)))
    S = {I}
    queue = [I]
    while queue:
        x1, x2 = queue.pop()
        for g1, g2 in gens:
            y = (mat2_mul(x1, g1, n1), mat2_mul(x2, g2, n2))
            if y not in S:
                S.add(y)
                queue.append(y)
    return frozenset(S)


def is_q8_pair(g1, g2, n):
    I2 = ((1, 0), (0, 1))
    mI2 = ((n - 1, 0), (0, n - 1))
    if mat2_mul(g1, g1, n) != mI2:
        return False
    if mat2_mul(g2, g2, n) != mI2:
        return False
    p12 = mat2_mul(g1, g2, n)
    p21 = mat2_mul(g2, g1, n)
    return p12 == mat2_mul(mI2, p21, n) and p12 != I2


def verify_exact_group_theory():
    print("\n--- Part 1: Exact Group Theory on SL(2, F_5) x SL(2, F_7) ---")
    sl5 = sl2_elements(5)
    sl7 = sl2_elements(7)
    assert len(sl5) == 120, f"Expected |SL(2,5)|=120, got {len(sl5)}"
    assert len(sl7) == 336, f"Expected |SL(2,7)|=336, got {len(sl7)}"

    def all_q8_subgroups(sl, p):
        mI = ((p - 1, 0), (0, p - 1))
        ord4 = [g for g in sl if mat2_mul(g, g, p) == mI]
        q8s = set()
        for i in range(len(ord4)):
            g1 = ord4[i]
            for j in range(i + 1, len(ord4)):
                g2 = ord4[j]
                if is_q8_pair(g1, g2, p):
                    q8s.add(gen_subgroup([g1, g2], p))
        return q8s

    def conjugacy_classes(subgroups, sl, p):
        rem = set(subgroups)
        classes = []
        while rem:
            rep = next(iter(rem))
            orb = set()
            for h in sl:
                conj = frozenset(mat2_conj(h, g, p) for g in rep)
                orb.add(conj)
            classes.append((rep, len(orb)))
            rem -= orb
        return classes

    q8s_5 = all_q8_subgroups(sl5, 5)
    cls_5 = conjugacy_classes(q8s_5, sl5, 5)
    assert len(cls_5) == 1, f"Expected 1 Q8 class in SL(2,5), got {len(cls_5)}"

    q8s_7 = all_q8_subgroups(sl7, 7)
    cls_7 = conjugacy_classes(q8s_7, sl7, 7)
    assert len(cls_7) == 2, f"Expected 2 Q8 classes in SL(2,7), got {len(cls_7)}"

    g1_5, g2_5 = ((2, 0), (0, 3)), ((0, 1), (4, 0))
    Q5_rep = gen_subgroup([g1_5, g2_5], 5)
    assert len(Q5_rep) == 8 and Q5_rep in q8s_5

    g1_7a, g2_7a = ((2, 3), (3, 5)), ((0, 1), (6, 0))
    g1_7b, g2_7b = ((2, 2), (1, 5)), ((0, 3), (2, 0))
    Q7a_rep = gen_subgroup([g1_7a, g2_7a], 7)
    Q7b_rep = gen_subgroup([g1_7b, g2_7b], 7)
    assert len(Q7a_rep) == 8 and len(Q7b_rep) == 8
    assert Q7a_rep in q8s_7 and Q7b_rep in q8s_7
    orb_7a = {frozenset(mat2_conj(h, g, 7) for g in Q7a_rep) for h in sl7}
    assert Q7b_rep not in orb_7a, "Q7a and Q7b must be non-conjugate in SL(2,7)"

    # Verify normalizer induced automorphism group sizes in Aut(Q8) = S_4 (order 24)
    def induced_aut_size(Q_rep, g1, g2, sl, p):
        norm = [h for h in sl if frozenset(mat2_conj(h, g, p) for g in Q_rep) == Q_rep]
        auts = {(mat2_conj(h, g1, p), mat2_conj(h, g2, p)) for h in norm}
        return len(norm), len(auts)

    n5, a5 = induced_aut_size(Q5_rep, g1_5, g2_5, sl5, 5)
    n7a, a7a = induced_aut_size(Q7a_rep, g1_7a, g2_7a, sl7, 7)
    n7b, a7b = induced_aut_size(Q7b_rep, g1_7b, g2_7b, sl7, 7)
    assert (n5, a5) == (24, 12), f"Expected (24, 12) for Q5, got {(n5, a5)}"
    assert (n7a, a7a) == (48, 24), f"Expected (48, 24) for Q7a, got {(n7a, a7a)}"
    assert (n7b, a7b) == (48, 24), f"Expected (48, 24) for Q7b, got {(n7b, a7b)}"
    # Since |Im(N_7)| = 24 = |Aut(Q8)| = |S_4|, the double-coset space A_4 \ S_4 / S_4 has size 1.
    # Therefore SL(2, Z/35Z) = SL(2, F_5) x SL(2, F_7) has EXACTLY 1 * 2 * 1 = 2 conjugacy classes
    # of full-parity Q8 subgroups: Q8_a and Q8_b.

    # Build Sylow-2 subgroup Q8 x Q16 of SL(2,5) x SL(2,7)
    mI7 = ((6, 0), (0, 6))
    ord8_7 = [g for g in sl7 if mat2_pow(g, 4, 7) == mI7]
    Q16_rep = None
    for s in ord8_7:
        H = gen_subgroup([s, g2_7a], 7)
        if len(H) == 16 and Q7a_rep.issubset(H):
            Q16_rep = H
            break
    assert Q16_rep is not None and len(Q16_rep) == 16

    I5, mI5 = ((1, 0), (0, 1)), ((4, 0), (0, 4))
    I7 = ((1, 0), (0, 1))

    def is_pure_local_ord4(elem):
        x, y = elem
        x_ord4 = (mat2_mul(x, x, 5) == mI5)
        y_ord4 = (mat2_mul(y, y, 7) == mI7)
        x_cent = (x == I5)
        y_cent = (y == I7)
        return (x_ord4 and y_cent) or (x_cent and y_ord4)

    def has_full_parity_q8(H):
        ord4_full = [
            e for e in H
            if mat2_mul(e[0], e[0], 5) == mI5 and mat2_mul(e[1], e[1], 7) == mI7
        ]
        for i in range(len(ord4_full)):
            x1, y1 = ord4_full[i]
            for j in range(i + 1, len(ord4_full)):
                x2, y2 = ord4_full[j]
                if is_q8_pair(x1, x2, 5) and is_q8_pair(y1, y2, 7):
                    return True
        return False

    prod_elems = [(x, y) for x in sorted(Q5_rep) for y in sorted(Q16_rep)]
    assert len(prod_elems) == 128

    non_abelian_pairs = 0
    non_abelian_no_full_q8 = 0

    for i in range(len(prod_elems)):
        e1 = prod_elems[i]
        if is_pure_local_ord4(e1):
            continue
        for j in range(i + 1, len(prod_elems)):
            e2 = prod_elems[j]
            if is_pure_local_ord4(e2):
                continue
            c12 = (mat2_mul(e1[0], e2[0], 5), mat2_mul(e1[1], e2[1], 7))
            c21 = (mat2_mul(e2[0], e1[0], 5), mat2_mul(e2[1], e1[1], 7))
            if c12 != c21:
                H = gen_product_subgroup([e1, e2], 5, 7)
                if any(is_pure_local_ord4(h) for h in H):
                    continue
                non_abelian_pairs += 1
                if not has_full_parity_q8(H):
                    non_abelian_no_full_q8 += 1

    assert non_abelian_pairs == 576, f"Expected 576 non-abelian pairs, got {non_abelian_pairs}"
    assert non_abelian_no_full_q8 == 0, f"Found {non_abelian_no_full_q8} counterexamples!"

    # Check abelian 2-subgroup cap in Q8 x Q16 avoiding pure-local order-4 elements
    ab_5 = {gen_subgroup([x], 5) for x in Q5_rep if mat2_mul(x, x, 5) == mI5}
    ab_7 = {gen_subgroup([y], 7) for y in Q16_rep if mat2_pow(y, 4, 7) == mI7 or mat2_mul(y, y, 7) == mI7}
    max_abelian_order = 0
    max_abelian_exp = 0
    for A5 in ab_5:
        for A7 in ab_7:
            valid = []
            for x in A5:
                for y in A7:
                    C = gen_product_subgroup([(x, y)], 5, 7)
                    if not any(is_pure_local_ord4(h) for h in C):
                        valid.append((x, y))
                        if len(C) > max_abelian_exp:
                            max_abelian_exp = len(C)
            H_all = gen_product_subgroup(valid, 5, 7)
            if not any(is_pure_local_ord4(h) for h in H_all):
                if len(H_all) > max_abelian_order:
                    max_abelian_order = len(H_all)
            else:
                for i in range(len(valid)):
                    for j in range(i, len(valid)):
                        H2 = gen_product_subgroup([valid[i], valid[j]], 5, 7)
                        if not any(is_pure_local_ord4(h) for h in H2):
                            if len(H2) > max_abelian_order:
                                max_abelian_order = len(H2)

    assert max_abelian_exp == 8, f"Expected max abelian element order 4, got {max_abelian_exp}"
    assert max_abelian_order == 8, f"Expected max abelian subgroup order 8, got {max_abelian_order}"

    print("[PASS] |SL(2,5)|=120 (1 Q8 class, |N|=24, |Im(N)|=12=A4), |SL(2,7)|=336 (2 Q8 classes, each |N|=48, |Im(N)|=24=S4).")
    print("[PASS] Exact full-parity Q8 conjugacy classes in SL(2, Z/35Z): 1 * 2 * 1 = 2 (Q8_a and Q8_b).")
    print(f"[PASS] Exhaustive Sylow-2 reduction: all {non_abelian_pairs} non-abelian pairs in Q8 x Q16 avoiding pure-local ord-4 contain a full-parity Q8 (0 exceptions).")
    print(f"[PASS] Abelian 2-subgroup cap avoiding pure-local ord-4: max order = {max_abelian_order}, max exponent = {max_abelian_exp} (C8 not excluded).")


# ============================================================================
# 2. 100-Digit Outward-Rounded Interval Arithmetic Linear Algebra (mpmath.iv)
# ============================================================================
def iv_zero():
    return mp.iv.mpc(0, 0)


def iv_one():
    return mp.iv.mpc(1, 0)


def iv_omega_powers(n):
    two_pi = mp.iv.mpf(2) * mp.iv.pi
    res = []
    for k in range(n):
        theta = (two_pi * mp.iv.mpf(k)) / mp.iv.mpf(n)
        res.append(mp.iv.mpc(mp.iv.cos(theta), mp.iv.sin(theta)))
    return res


def iv_mat_mul(A, B):
    n = len(A)
    return [[sum((A[i][m] * B[m][j] for m in range(n)), iv_zero()) for j in range(n)] for i in range(n)]


def iv_mat_dag(A):
    n = len(A)
    return [[mp.iv.mpc(A[j][i].real, -A[j][i].imag) for j in range(n)] for i in range(n)]


def iv_mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def iv_mat_norm_inf_upper(A):
    best = mp.mpf(0)
    for row in A:
        for z in row:
            v = abs(z).b
            if v > best:
                best = v
    return best


def iv_disp_mat(u, n, om):
    a, b = u[0] % n, u[1] % n
    tau_exp = (n + 1) // 2
    D = [[iv_zero() for _ in range(n)] for _ in range(n)]
    for k in range(n):
        j = (k + a) % n
        e = (tau_exp * a * b + b * k) % n
        D[j][k] = om[e]
    return D


def iv_parity_mat(n):
    P = [[iv_zero() for _ in range(n)] for _ in range(n)]
    for k in range(n):
        P[(-k) % n][k] = iv_one()
    return P


def iv_complex_sqrt(z):
    """Exact outward-rounded complex square root using only real mp.iv.sqrt."""
    x, y = z.real, z.imag
    r = mp.iv.sqrt(x * x + y * y)
    half = mp.iv.mpf(1) / mp.iv.mpf(2)
    if x.a > mp.mpf(0):
        u = mp.iv.sqrt((r + x) * half)
        v = y / (mp.iv.mpf(2) * u)
        return mp.iv.mpc(u, v)
    if x.b < mp.mpf(0):
        # sqrt(z) = i * sqrt(-z)
        nx, ny = -x, -y
        u = mp.iv.sqrt((r + nx) * half)
        v = ny / (mp.iv.mpf(2) * u)
        return mp.iv.mpc(-v, u)
    # x straddles 0, so |y| is bounded away from 0
    inv_sqrt2 = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(2))
    if y.a > mp.mpf(0):
        # w = -i * z = y - i x has Re(w) = y > 0; sqrt(z) = ((1+i)/sqrt(2)) * sqrt(w)
        w = mp.iv.mpc(y, -x)
        sw = iv_complex_sqrt(w)
        return mp.iv.mpc(inv_sqrt2, inv_sqrt2) * sw
    if y.b < mp.mpf(0):
        # w = i * z = -y + i x has Re(w) = -y > 0; sqrt(z) = ((1-i)/sqrt(2)) * sqrt(w)
        w = mp.iv.mpc(-y, x)
        sw = iv_complex_sqrt(w)
        return mp.iv.mpc(inv_sqrt2, -inv_sqrt2) * sw
    raise AssertionError(f"iv_complex_sqrt called near zero: {z}")


def iv_weil_involution(g, n, parity_sign, om):
    """
    Construct outward-rounded 100-digit interval matrix for the metaplectic lift U_g
    normalized so U_g^2 = (parity_sign) * P_n (hence U_g^2 = +I on V_n^{parity_sign}).
    """
    a, b, c, d = g[0][0] % n, g[0][1] % n, g[1][0] % n, g[1][1] % n
    tau_exp = (n + 1) // 2
    U = [[iv_zero() for _ in range(n)] for _ in range(n)]
    if b == 0:
        for k in range(n):
            j = (a * k) % n
            e = (tau_exp * a * c * k * k) % n
            U[j][k] = om[e]
    else:
        binv = pow(b, -1, n)
        inv_sqrt_n = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(n))
        for j in range(n):
            for k in range(n):
                e = (tau_exp * binv * (a * k * k - 2 * j * k + d * j * j)) % n
                U[j][k] = om[e] * inv_sqrt_n

    U2 = iv_mat_mul(U, U)
    P = iv_parity_mat(n)
    c_scal = U2[0][0]
    cP = [[c_scal * P[i][j] for j in range(n)] for i in range(n)]
    err_sq = iv_mat_norm_inf_upper(iv_mat_sub(U2, cP))
    assert err_sq < mp.mpf("1e-80"), f"U^2 != c P_n: {err_sq}"

    fac = iv_one() / iv_complex_sqrt(c_scal * mp.iv.mpf(parity_sign))
    Un = [[fac * x for x in row] for row in U]

    I = [[iv_one() if i == j else iv_zero() for j in range(n)] for i in range(n)]
    err_unit = iv_mat_norm_inf_upper(iv_mat_sub(iv_mat_mul(iv_mat_dag(Un), Un), I))
    assert err_unit < mp.mpf("1e-80"), f"Unitarity error: {err_unit}"

    target_sq = [[mp.iv.mpf(parity_sign) * P[i][j] for j in range(n)] for i in range(n)]
    err_sq2 = iv_mat_norm_inf_upper(iv_mat_sub(iv_mat_mul(Un, Un), target_sq))
    assert err_sq2 < mp.mpf("1e-80"), f"Normalized square error: {err_sq2}"

    for u in ((1, 0), (0, 1)):
        gu = ((a * u[0] + b * u[1]) % n, (c * u[0] + d * u[1]) % n)
        lhs = iv_mat_mul(iv_mat_mul(Un, iv_disp_mat(u, n, om)), iv_mat_dag(Un))
        rhs = iv_disp_mat(gu, n, om)
        err_cov = iv_mat_norm_inf_upper(iv_mat_sub(lhs, rhs))
        assert err_cov < mp.mpf("1e-80"), f"Covariance error for {u}: {err_cov}"
    return Un


def iv_joint_eigenspaces(g1, g2, n, parity_sign):
    om = iv_omega_powers(n)
    U1 = iv_weil_involution(g1, n, parity_sign, om)
    U2 = iv_weil_involution(g2, n, parity_sign, om)
    P = iv_parity_mat(n)
    I = [[iv_one() if i == j else iv_zero() for j in range(n)] for i in range(n)]
    half = mp.iv.mpf(1) / mp.iv.mpf(2)
    Pv = [[(I[i][j] + mp.iv.mpf(parity_sign) * P[i][j]) * half for j in range(n)] for i in range(n)]

    comm = iv_mat_mul(Pv, iv_mat_mul(iv_mat_sub(iv_mat_mul(U1, U2), iv_mat_mul(U2, U1)), Pv))
    err_comm = iv_mat_norm_inf_upper(comm)
    assert err_comm < mp.mpf("1e-80"), f"Commutator error on V^{parity_sign}: {err_comm}"

    dims = {}
    projs = {}
    for s1 in (1, -1):
        for s2 in (1, -1):
            P1 = [[(I[i][j] + mp.iv.mpf(s1) * U1[i][j]) * half for j in range(n)] for i in range(n)]
            P2 = [[(I[i][j] + mp.iv.mpf(s2) * U2[i][j]) * half for j in range(n)] for i in range(n)]
            Proj = iv_mat_mul(Pv, iv_mat_mul(P1, P2))
            tr = sum((Proj[i][i] for i in range(n)), iv_zero())
            tr_re = tr.real
            tr_im = tr.imag
            assert abs(tr_im).b < mp.mpf("1e-80"), f"Non-real projector trace: {tr_im}"
            k_cand = int(mp.nint(tr_re.mid))
            assert abs(tr_re - mp.iv.mpf(k_cand)).b < mp.mpf("1e-80"), f"Trace not integer: {tr_re}"
            dims[(s1, s2)] = k_cand
            projs[(s1, s2)] = Proj
    return dims, projs, om


def verify_joint_parity_signatures():
    print("\n--- Part 2: 100-Digit Interval Verification of Joint-Parity Signatures (d=35, 99, 195) ---")
    cases = [
        ("d=35, A=5 (+)",   ((2, 0), (0, 3)), ((0, 1), (4, 0)),  5, +1, [0, 1, 1, 1]),
        ("d=35, B=7a (-)",  ((2, 3), (3, 5)), ((0, 1), (6, 0)),  7, -1, [0, 1, 1, 1]),
        ("d=35, B=7b (-)",  ((2, 2), (1, 5)), ((0, 3), (2, 0)),  7, -1, [0, 1, 1, 1]),
        ("d=99, A=9 (+)",   ((2, 2), (2, 7)), ((0, 1), (8, 0)),  9, +1, [1, 1, 1, 2]),
        ("d=99, B=11 (-)",  ((1, 3), (3, 10)), ((0, 1), (10, 0)), 11, -1, [1, 1, 1, 2]),
        ("d=195, A=13 (+)", ((5, 0), (0, 8)), ((0, 1), (12, 0)), 13, +1, [1, 2, 2, 2]),
        ("d=195, B=15 (-)", ((5, 2), (2, 10)), ((0, 1), (14, 0)), 15, -1, [1, 2, 2, 2]),
    ]
    for label, g1, g2, n, sign, expected_sorted in cases:
        dims, _, _ = iv_joint_eigenspaces(g1, g2, n, sign)
        got_sorted = sorted(dims.values())
        assert got_sorted == expected_sorted, f"{label}: expected {expected_sorted}, got {got_sorted}"
        print(f"[PASS] {label:16s}: commuting joint-parity dims = {got_sorted}")


# ============================================================================
# 3. 100-Digit Interval Gaussian Elimination for Both SL(2, Z/35Z) Q8 Classes
# ============================================================================
def iv_extract_unit_vec_from_rank1_proj(Proj):
    n = len(Proj)
    best_col = -1
    best_lb = mp.mpf(0)
    for col in range(n):
        v = [Proj[row][col] for row in range(n)]
        norm_sq = sum(((x.real * x.real + x.imag * x.imag) for x in v), mp.iv.mpf(0))
        if norm_sq.a > best_lb:
            best_lb = norm_sq.a
            best_col = col
    assert best_col >= 0 and best_lb > mp.mpf("1e-5"), f"Rank-1 projector column norm too small: {best_lb}"
    v = [Proj[row][best_col] for row in range(n)]
    norm_sq = sum(((x.real * x.real + x.imag * x.imag) for x in v), mp.iv.mpf(0))
    inv_norm = mp.iv.mpf(1) / mp.iv.sqrt(norm_sq)
    unit_v = [x * inv_norm for x in v]
    check_n = sum(((x.real * x.real + x.imag * x.imag) for x in unit_v), mp.iv.mpf(0))
    assert abs(check_n - mp.iv.mpf(1)).b < mp.mpf("1e-80")
    pv = [sum((Proj[i][j] * unit_v[j] for j in range(n)), iv_zero()) for i in range(n)]
    err_eig = max(abs(pv[i] - unit_v[i]).b for i in range(n))
    assert err_eig < mp.mpf("1e-80"), f"Eigenvector error: {err_eig}"
    return unit_v


def iv_inner(u, v):
    return sum((mp.iv.mpc(u[i].real, -u[i].imag) * v[i] for i in range(len(u))), iv_zero())


def iv_mat_vec(A, v):
    n = len(A)
    return [sum((A[i][j] * v[j] for j in range(n)), iv_zero()) for i in range(n)]


def iv_gauss_solve_real(A_in, b_in):
    """
    Rigorous outward-rounded interval Gaussian elimination with partial pivoting
    for a 6x6 real interval matrix A_in and RHS vector b_in.
    """
    m = len(b_in)
    A = [[A_in[i][j] for j in range(m)] for i in range(m)]
    b = [b_in[i] for i in range(m)]
    for col in range(m):
        piv = -1
        best_lb = mp.mpf(0)
        for r in range(col, m):
            lb = abs(A[r][col]).a
            if lb > best_lb:
                best_lb = lb
                piv = r
        assert piv >= 0 and best_lb > mp.mpf("1e-20"), f"Singular/zero pivot at col {col}: lb={best_lb}"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        piv_val = A[col][col]
        for r in range(col + 1, m):
            fac = A[r][col] / piv_val
            for c in range(col + 1, m):
                A[r][c] = A[r][c] - fac * A[col][c]
            b[r] = b[r] - fac * b[col]
    x = [mp.iv.mpf(0) for _ in range(m)]
    for r in range(m - 1, -1, -1):
        s = b[r]
        for c in range(r + 1, m):
            s = s - A[r][c] * x[c]
        x[r] = s / A[r][r]
    return x


def verify_all_q8_classes_d35():
    print("\n--- Part 3: 100-Digit Interval Certification of Both SL(2, Z/35Z) Q8 Classes ---")
    g1_5, g2_5 = ((2, 0), (0, 3)), ((0, 1), (4, 0))
    dims5, projs5, om5 = iv_joint_eigenspaces(g1_5, g2_5, 5, +1)
    z5 = [k for k, v in dims5.items() if v == 0][0]
    keys5 = sorted(k for k, v in dims5.items() if v == 1)
    a_vecs = [iv_extract_unit_vec_from_rank1_proj(projs5[k]) for k in keys5]

    classes = [
        (
            "Q8_a",
            ((2, 3), (3, 5)),
            ((0, 1), (6, 0)),
            [((2, 1), (1, 0)), ((2, 2), (3, 1)), ((0, 1), (2, 1)),
             ((2, 2), (1, 1)), ((1, 2), (1, 0)), ((1, 1), (3, 1))],
        ),
        (
            "Q8_b",
            ((2, 2), (1, 5)),
            ((0, 3), (2, 0)),
            [((0, 1), (1, 0)), ((2, 2), (0, 1)), ((1, 1), (1, 1)),
             ((1, 2), (3, 1)), ((2, 2), (3, 1)), ((0, 1), (1, 2))],
        ),
    ]

    two_thirds = mp.iv.mpf(2) / mp.iv.mpf(3)
    one_third = mp.iv.mpf(1) / mp.iv.mpf(3)
    one_sixth = mp.iv.mpf(1) / mp.iv.mpf(6)
    one_iv = mp.iv.mpf(1)

    global_min_lb = mp.mpf(1000)

    for name, g1_7, g2_7, uv_list in classes:
        dims7, projs7, om7 = iv_joint_eigenspaces(g1_7, g2_7, 7, -1)
        z7 = [k for k, v in dims7.items() if v == 0][0]
        lam = (z5[0] * z7[0], z5[1] * z7[1])
        b_vecs = [
            iv_extract_unit_vec_from_rank1_proj(projs7[(lam[0] * k[0], lam[1] * k[1])])
            for k in keys5
        ]

        M_rows = []
        t_vec = []
        for u, v in uv_list:
            D5 = iv_disp_mat(u, 5, om5)
            D7 = iv_disp_mat(v, 7, om7)
            A5 = [[iv_inner(a_vecs[r], iv_mat_vec(D5, a_vecs[s])) for s in range(3)] for r in range(3)]
            B7 = [[iv_inner(b_vecs[r], iv_mat_vec(D7, b_vecs[s])) for s in range(3)] for r in range(3)]

            diag_sum = sum((A5[r][r] * B7[r][r] for r in range(3)), iv_zero())
            assert abs(diag_sum.imag).b < mp.mpf("1e-80")
            t_val = diag_sum.real * one_third

            c01 = A5[0][1] * B7[0][1]
            c02 = A5[0][2] * B7[0][2]
            c12 = A5[1][2] * B7[1][2]
            row = [
                two_thirds * c01.real,
                -two_thirds * c01.imag,
                two_thirds * c02.real,
                -two_thirds * c02.imag,
                two_thirds * c12.real,
                -two_thirds * c12.imag,
            ]
            M_rows.append(row)
            t_vec.append(t_val)

        class_min_lb = mp.mpf(1000)
        max_width = mp.mpf(0)

        for mask in range(64):
            rhs = []
            for k in range(6):
                sgn = one_sixth if ((mask >> k) & 1) else -one_sixth
                rhs.append(sgn - t_vec[k])
            x = iv_gauss_solve_real(M_rows, rhs)

            v1 = abs(x[0] * x[0] + x[1] * x[1] - one_iv)
            v2 = abs(x[2] * x[2] + x[3] * x[3] - one_iv)
            v3 = abs(x[4] * x[4] + x[5] * x[5] - one_iv)
            lb = max(v1.a, v2.a, v3.a)
            w = max(v1.delta, v2.delta, v3.delta)
            if w > max_width:
                max_width = w
            assert lb > mp.mpf("1e-1"), f"{name} mask={mask}: violation lb too small ({lb})"
            if lb < class_min_lb:
                class_min_lb = lb

        if class_min_lb < global_min_lb:
            global_min_lb = class_min_lb

        lb_str = mp.nstr(class_min_lb, 12)
        w_str = mp.nstr(max_width, 4)
        print(f"[PASS] {name:6s} | lam={lam} | 64/64 signs excluded | min_viol_lb = {lb_str} | max_iv_width = {w_str}")

    assert global_min_lb > mp.mpf("0.27")
    print(f"[PASS] Global certified lower bound across both SL(2, Z/35Z) classes (128 systems): {mp.nstr(global_min_lb, 12)} > 0.")


def main():
    print("=== Round 246 Verification Suite ===")
    run_self_ast_audit()
    verify_exact_group_theory()
    verify_joint_parity_signatures()
    verify_all_q8_classes_d35()
    print("\nALL ROUND 246 CHECKS PASSED.")


if __name__ == "__main__":
    main()
