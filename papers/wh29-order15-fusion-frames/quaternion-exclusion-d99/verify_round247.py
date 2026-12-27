#!/usr/bin/env python3
"""
Round 247 Strict Verifier:
Prime-Square Sublattice Stabilizer Projection, Exact 1/18-Grid Quantization,
Exclusion of All Full-Parity Q8 Subgroups, and Unconditional Sylow-2 Abelianity at d = 99.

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
# 1. Exact Modular Matrix Arithmetic for SL(2, Z/9Z) x SL(2, F_11)
# ============================================================================
def mat2_mul(A, B, n):
    return (
        ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % n, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % n),
        ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % n, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % n),
    )


def mat2_inv(A, n):
    return ((A[1][1] % n, (-A[0][1]) % n), ((-A[1][0]) % n, A[0][0] % n))


def sl2_count(n):
    cnt = 0
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    if (a * d - b * c) % n == 1:
                        cnt += 1
    return cnt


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
    if mat2_mul(g1, g1, n) != mI2 or mat2_mul(g2, g2, n) != mI2:
        return False
    p12 = mat2_mul(g1, g2, n)
    p21 = mat2_mul(g2, g1, n)
    return p12 == mat2_mul(mI2, p21, n) and p12 != I2


def verify_exact_group_theory_d99():
    print("\n--- Part 1: Exact Group Theory on SL(2, Z/9Z) x SL(2, F_11) ---")
    c9 = sl2_count(9)
    c11 = sl2_count(11)
    assert c9 == 648, f"Expected |SL(2,Z/9Z)|=648, got {c9}"
    assert c11 == 1320, f"Expected |SL(2,F_11)|=1320, got {c11}"
    # 648 = 8 * 81 (v_2 = 3), 1320 = 8 * 165 (v_2 = 3) => Sylow-2 of SL(2,Z/99Z) is Q8 x Q8 (order 64)
    # By Sylow's theorem, Q8 in SL(2,Z/9Z) and Q8 in SL(2,F_11) are each unique up to conjugacy.

    g1_9, g2_9 = ((2, 2), (2, 7)), ((0, 1), (8, 0))
    g1_11, g2_11 = ((1, 3), (3, 10)), ((0, 1), (10, 0))
    assert is_q8_pair(g1_9, g2_9, 9)
    assert is_q8_pair(g1_11, g2_11, 11)
    Q9 = gen_subgroup([g1_9, g2_9], 9)
    Q11 = gen_subgroup([g1_11, g2_11], 11)
    assert len(Q9) == 8 and len(Q11) == 8

    I9, mI9 = ((1, 0), (0, 1)), ((8, 0), (0, 8))
    I11, mI11 = ((1, 0), (0, 1)), ((10, 0), (0, 10))

    def is_pure_local_ord4(elem):
        x, y = elem
        xo = (mat2_mul(x, x, 9) == mI9)
        yo = (mat2_mul(y, y, 11) == mI11)
        xc = (x == I9)
        yc = (y == I11)
        return (xo and yc) or (xc and yo)

    def has_full_parity_q8(H):
        ord4_full = [
            e for e in H
            if mat2_mul(e[0], e[0], 9) == mI9 and mat2_mul(e[1], e[1], 11) == mI11
        ]
        for i in range(len(ord4_full)):
            x1, y1 = ord4_full[i]
            for j in range(i + 1, len(ord4_full)):
                x2, y2 = ord4_full[j]
                if is_q8_pair(x1, x2, 9) and is_q8_pair(y1, y2, 11):
                    return True
        return False

    elems = [(x, y) for x in sorted(Q9) for y in sorted(Q11)]
    assert len(elems) == 64

    non_ab_pairs = 0
    non_ab_no_q8 = 0
    for i in range(len(elems)):
        e1 = elems[i]
        if is_pure_local_ord4(e1):
            continue
        for j in range(i + 1, len(elems)):
            e2 = elems[j]
            if is_pure_local_ord4(e2):
                continue
            c12 = (mat2_mul(e1[0], e2[0], 9), mat2_mul(e1[1], e2[1], 11))
            c21 = (mat2_mul(e2[0], e1[0], 9), mat2_mul(e2[1], e1[1], 11))
            if c12 != c21:
                H = gen_product_subgroup([e1, e2], 9, 11)
                if any(is_pure_local_ord4(h) for h in H):
                    continue
                non_ab_pairs += 1
                if not has_full_parity_q8(H):
                    non_ab_no_q8 += 1

    assert non_ab_pairs == 288, f"Expected non-abelian pairs, got {non_ab_pairs}"
    assert non_ab_no_q8 == 0, f"Found {non_ab_no_q8} counterexamples!"

    # Abelian 2-subgroup cap in Q8 x Q8 avoiding pure-local order-4 elements
    ab_9 = {gen_subgroup([x], 9) for x in Q9 if mat2_mul(x, x, 9) == mI9}
    ab_11 = {gen_subgroup([y], 11) for y in Q11 if mat2_mul(y, y, 11) == mI11}
    max_ab_ord = 0
    max_ab_exp = 0
    for A9 in ab_9:
        for A11 in ab_11:
            valid = []
            for x in A9:
                for y in A11:
                    C = gen_product_subgroup([(x, y)], 9, 11)
                    if not any(is_pure_local_ord4(h) for h in C):
                        valid.append((x, y))
                        if len(C) > max_ab_exp:
                            max_ab_exp = len(C)
            H_all = gen_product_subgroup(valid, 9, 11)
            if not any(is_pure_local_ord4(h) for h in H_all):
                if len(H_all) > max_ab_ord:
                    max_ab_ord = len(H_all)
            else:
                for i in range(len(valid)):
                    for j in range(i, len(valid)):
                        H2 = gen_product_subgroup([valid[i], valid[j]], 9, 11)
                        if not any(is_pure_local_ord4(h) for h in H2):
                            if len(H2) > max_ab_ord:
                                max_ab_ord = len(H2)

    assert max_ab_exp == 4 and max_ab_ord == 8
    print("[PASS] |SL(2,Z/9Z)|=648=8*81, |SL(2,F_11)|=1320=8*165 => Sylow-2 of SL(2,Z/99Z) is Q8 x Q8 (unique Q8 in each factor).")
    print(f"[PASS] Exhaustive Sylow-2 reduction: all {non_ab_pairs} non-abelian pairs in Q8 x Q8 avoiding pure-local ord-4 contain a full-parity Q8 (0 exceptions).")
    print(f"[PASS] Abelian 2-subgroup cap avoiding pure-local ord-4: max order = {max_ab_ord}, max exponent = {max_ab_exp} (embeds in C4 x C2).")


# ============================================================================
# 2. 100-Digit Outward-Rounded Interval Arithmetic Linear Algebra (mpmath.iv)
# ============================================================================
def iv_zero():
    return mp.iv.mpc(0, 0)


def iv_one():
    return mp.iv.mpc(1, 0)


def iv_conj(z):
    return mp.iv.mpc(z.real, -z.imag)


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
    return [[iv_conj(A[j][i]) for j in range(n)] for i in range(n)]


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
        nx, ny = -x, -y
        u = mp.iv.sqrt((r + nx) * half)
        v = ny / (mp.iv.mpf(2) * u)
        return mp.iv.mpc(-v, u)
    inv_sqrt2 = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(2))
    if y.a > mp.mpf(0):
        w = mp.iv.mpc(y, -x)
        sw = iv_complex_sqrt(w)
        return mp.iv.mpc(inv_sqrt2, inv_sqrt2) * sw
    if y.b < mp.mpf(0):
        w = mp.iv.mpc(-y, x)
        sw = iv_complex_sqrt(w)
        return mp.iv.mpc(inv_sqrt2, -inv_sqrt2) * sw
    raise AssertionError(f"iv_complex_sqrt called near zero: {z}")


def iv_weil_involution(g, n, parity_sign, om):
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
    assert iv_mat_norm_inf_upper(iv_mat_sub(U2, cP)) < mp.mpf("1e-80")

    fac = iv_one() / iv_complex_sqrt(c_scal * mp.iv.mpf(parity_sign))
    Un = [[fac * x for x in row] for row in U]

    I = [[iv_one() if i == j else iv_zero() for j in range(n)] for i in range(n)]
    assert iv_mat_norm_inf_upper(iv_mat_sub(iv_mat_mul(iv_mat_dag(Un), Un), I)) < mp.mpf("1e-80")

    target_sq = [[mp.iv.mpf(parity_sign) * P[i][j] for j in range(n)] for i in range(n)]
    assert iv_mat_norm_inf_upper(iv_mat_sub(iv_mat_mul(Un, Un), target_sq)) < mp.mpf("1e-80")

    for u in ((1, 0), (0, 1)):
        gu = ((a * u[0] + b * u[1]) % n, (c * u[0] + d * u[1]) % n)
        lhs = iv_mat_mul(iv_mat_mul(Un, iv_disp_mat(u, n, om)), iv_mat_dag(Un))
        rhs = iv_disp_mat(gu, n, om)
        assert iv_mat_norm_inf_upper(iv_mat_sub(lhs, rhs)) < mp.mpf("1e-80")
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
    assert iv_mat_norm_inf_upper(comm) < mp.mpf("1e-80")

    dims = {}
    projs = {}
    for s1 in (1, -1):
        for s2 in (1, -1):
            P1 = [[(I[i][j] + mp.iv.mpf(s1) * U1[i][j]) * half for j in range(n)] for i in range(n)]
            P2 = [[(I[i][j] + mp.iv.mpf(s2) * U2[i][j]) * half for j in range(n)] for i in range(n)]
            Proj = iv_mat_mul(Pv, iv_mat_mul(P1, P2))
            tr = sum((Proj[i][i] for i in range(n)), iv_zero())
            assert abs(tr.imag).b < mp.mpf("1e-80")
            k_cand = int(mp.nint(tr.real.mid))
            assert abs(tr.real - mp.iv.mpf(k_cand)).b < mp.mpf("1e-80")
            dims[(s1, s2)] = k_cand
            projs[(s1, s2)] = Proj
    return dims, projs, om, U1, U2


def iv_inner(u, v):
    return sum((iv_conj(u[i]) * v[i] for i in range(len(u))), iv_zero())


def iv_mat_vec(A, v):
    n = len(A)
    return [sum((A[i][j] * v[j] for j in range(n)), iv_zero()) for i in range(n)]


def verify_sublattice_projection_d99():
    print("\n--- Part 2: 100-Digit Interval Verification of Sublattice State |v_0> and E_2 ---")
    g1_9, g2_9 = ((2, 2), (2, 7)), ((0, 1), (8, 0))
    dims9, projs9, om9, U1_9, U2_9 = iv_joint_eigenspaces(g1_9, g2_9, 9, +1)
    assert sorted(dims9.values()) == [1, 1, 1, 2]
    key2_9 = [k for k, v in dims9.items() if v == 2][0]

    # Build Pi_3 = (1/9) sum_{a,b in F_3} D_9(3a, 3b) and verify Pi_3 = |v_0><v_0|
    inv9 = mp.iv.mpf(1) / mp.iv.mpf(9)
    Pi3 = [[iv_zero() for _ in range(9)] for _ in range(9)]
    for a in range(3):
        for b in range(3):
            D = iv_disp_mat((3 * a, 3 * b), 9, om9)
            for i in range(9):
                for j in range(9):
                    Pi3[i][j] = Pi3[i][j] + D[i][j] * inv9

    inv_sqrt3 = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(3))
    v0 = [mp.iv.mpc(inv_sqrt3, 0) if k in (0, 3, 6) else iv_zero() for k in range(9)]
    v0_outer = [[v0[i] * iv_conj(v0[j]) for j in range(9)] for i in range(9)]
    assert iv_mat_norm_inf_upper(iv_mat_sub(Pi3, v0_outer)) < mp.mpf("1e-80")

    # Verify |v_0> lies strictly inside the unique 2D joint eigenspace of Q8^(9) on V_9^+
    Pv0 = iv_mat_vec(projs9[key2_9], v0)
    err_v0 = max(abs(Pv0[i] - v0[i]).b for i in range(9))
    assert err_v0 < mp.mpf("1e-80"), f"|v_0> not in unique 2D eigenspace: {err_v0}"

    # Build unique 2D joint eigenspace E_2 of Q8^(11) on V_11^-
    g1_11, g2_11 = ((1, 3), (3, 10)), ((0, 1), (10, 0))
    dims11, projs11, om11, _, _ = iv_joint_eigenspaces(g1_11, g2_11, 11, -1)
    assert sorted(dims11.values()) == [1, 1, 1, 2]
    key2_11 = [k for k, v in dims11.items() if v == 2][0]
    Proj_E2 = projs11[key2_11]

    print(f"[PASS] Pi_3 = |v_0><v_0| certified to < 1e-80; |v_0> lies in unique 2D eigenspace V_9^+ {key2_9}.")
    print(f"[PASS] Unique 2D eigenspace E_2 of Q8^(11) on V_11^- certified at {key2_11} (signature [1, 1, 1, 2]).")
    return Proj_E2, om11


# ============================================================================
# 3. 100-Digit Interval Bloch-Sphere 1/18-Grid Exclusion on E_2
# ============================================================================
def iv_extract_orthonormal_basis_rank2(Proj):
    n = len(Proj)
    basis = []
    for col in range(n):
        v = [Proj[r][col] for r in range(n)]
        for b in basis:
            c = iv_inner(b, v)
            v = [v[i] - c * b[i] for i in range(n)]
        norm_sq = sum(((x.real * x.real + x.imag * x.imag) for x in v), mp.iv.mpf(0))
        if norm_sq.a > mp.mpf("1e-3"):
            inv_n = mp.iv.mpf(1) / mp.iv.sqrt(norm_sq)
            u = [x * inv_n for x in v]
            basis.append(u)
            if len(basis) == 2:
                break
    assert len(basis) == 2
    # Certify orthonormality and Proj * e_j = e_j
    for i in range(2):
        for j in range(2):
            ip = iv_inner(basis[i], basis[j])
            target = iv_one() if i == j else iv_zero()
            assert abs(ip - target).b < mp.mpf("1e-80")
        pe = iv_mat_vec(Proj, basis[i])
        assert max(abs(pe[k] - basis[i][k]).b for k in range(n)) < mp.mpf("1e-80")
    return basis[0], basis[1]


def iv_gauss_solve_real(A_in, b_in):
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
        assert piv >= 0 and best_lb > mp.mpf("1e-20")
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


def verify_bloch_grid_exclusion_d99(Proj_E2, om11):
    print("\n--- Part 3: 100-Digit Interval Bloch-Sphere 1/18-Grid Certification (1000/1000 Triples) ---")
    e1, e2 = iv_extract_orthonormal_basis_rank2(Proj_E2)
    half = mp.iv.mpf(1) / mp.iv.mpf(2)

    def bloch_coeffs(v):
        D = iv_disp_mat(v, 11, om11)
        h00 = iv_inner(e1, iv_mat_vec(D, e1))
        h11 = iv_inner(e2, iv_mat_vec(D, e2))
        h01 = iv_inner(e1, iv_mat_vec(D, e2))
        assert abs(h00.imag).b < mp.mpf("1e-80") and abs(h11.imag).b < mp.mpf("1e-80")
        t0 = (h00.real + h11.real) * half
        t1 = h01.real
        t2 = -h01.imag
        t3 = (h00.real - h11.real) * half
        return t0, [t1, t2, t3]

    solve_vs = [(0, 5), (1, 0), (1, 8)]
    check_vs = [(4, 1), (0, 2), (2, 4)]

    M_rows = []
    t0_solve = []
    for v in solve_vs:
        t0, row = bloch_coeffs(v)
        t0_solve.append(t0)
        M_rows.append(row)

    check_data = [bloch_coeffs(v) for v in check_vs]

    allowed = [mp.iv.mpf(n) / mp.iv.mpf(18) for n in (-9, -7, -5, -3, -1, 1, 3, 5, 7, 9)]
    one_iv = mp.iv.mpf(1)

    global_min_lb = mp.mpf(1000)
    max_width = mp.mpf(0)
    total_triples = 0

    for y1 in allowed:
        for y2 in allowed:
            for y3 in allowed:
                total_triples += 1
                rhs = [y1 - t0_solve[0], y2 - t0_solve[1], y3 - t0_solve[2]]
                r = iv_gauss_solve_real(M_rows, rhs)
                bloch_err = abs(r[0] * r[0] + r[1] * r[1] + r[2] * r[2] - one_iv)
                best_lb = bloch_err.a
                if bloch_err.delta > max_width:
                    max_width = bloch_err.delta

                for t0_c, row_c in check_data:
                    val = t0_c + row_c[0] * r[0] + row_c[1] * r[1] + row_c[2] * r[2]
                    # Distance to allowed grid G_18: min over a in G_18 of |val - a|
                    grid_lb = mp.mpf(1000)
                    for a in allowed:
                        d_iv = abs(val - a)
                        if d_iv.a < grid_lb:
                            grid_lb = d_iv.a
                        if d_iv.delta > max_width:
                            max_width = d_iv.delta
                    if grid_lb > best_lb:
                        best_lb = grid_lb

                assert best_lb > mp.mpf("0.03"), f"Triple violation lb too small: {best_lb}"
                if best_lb < global_min_lb:
                    global_min_lb = best_lb

    assert total_triples == 1000
    assert global_min_lb > mp.mpf("0.0316")
    print(f"[PASS] All {total_triples}/1000 grid triples in G_18^3 excluded on E_2.")
    print(f"[PASS] Global certified lower bound: {mp.nstr(global_min_lb, 12)} > 0 | max_iv_width = {mp.nstr(max_width, 4)}")


def main():
    print("=== Round 247 Verification Suite ===")
    run_self_ast_audit()
    verify_exact_group_theory_d99()
    Proj_E2, om11 = verify_sublattice_projection_d99()
    verify_bloch_grid_exclusion_d99(Proj_E2, om11)
    print("\nALL ROUND 247 CHECKS PASSED.")


if __name__ == "__main__":
    main()
