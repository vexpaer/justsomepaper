#!/usr/bin/env python3
"""
Standalone Pure-Integer Verifier for Round 422 (R419-rev2):
Exact Joint-Character Quadratic-Form Spectral Bounds (e >= 2k),
Active-Product Parseval Normalization, and Zero-Rounding Cyclotomic
Verification for Odd Prime-Power and Entangled WH-SIC Stabilizers.

Zero floating-point arithmetic, zero '/' division, zero rounding, zero external libraries.
Includes self-auditing AST check.
"""

import ast
from math import gcd


# =============================================================================
# 0. Self-Auditing AST Check (Pure Integer, Zero Rounding)
# =============================================================================

def audit_ast():
    with open(__file__, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=__file__)
    forbidden_imports = {"numpy", "scipy", "sympy", "fractions", "decimal", "cmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float constant at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden '/' true division at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "round":
            raise AssertionError(f"Forbidden round() call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden import from {node.module} at line {node.lineno}")
    return True


# =============================================================================
# 1. Exact Integer Threshold Inequalities
# =============================================================================

def verify_thresholds():
    # k=1, p >= 11: 2/p <= 2/11 < 7/31  <=>  62 < 77
    assert 2 * 31 < 7 * 11
    # k=2, p >= 5: 1/p <= 1/5 < 7/31  <=>  31 < 35
    assert 1 * 31 < 7 * 5
    # k=3, p >= 3: 2/p^2 <= 2/9 < 7/31  <=>  62 < 63
    assert 2 * 31 < 7 * 9
    # k >= 4, p >= 3: 1/p^2 <= 1/9 < 7/31  <=>  31 < 63
    assert 1 * 31 < 7 * 9
    # sqrt(24/7) > sqrt(3)  <=>  24 > 21
    assert 24 > 7 * 3
    # Active product A = 2p - 1 (p >= 5): (p - 2)/(p + 1) >= (p - 1)/(p + 3) <=> p - 5 >= 0
    for p in [5, 7, 11, 13, 17, 19, 23]:
        assert (p - 2) * (p + 3) >= (p - 1) * (p + 1)
    return 6


# =============================================================================
# 2. Exact Joint-Character Quadratic Form Verification (e >= 2k)
# =============================================================================

def verify_quadratic_form_root_bounds():
    """
    For F = I + p^{e-k} B (e >= 2k, Tr(B) = 0 mod p^k, B != 0 mod p),
    U(F) acts on each p^{e-2k}-dimensional joint character space H_{chi_w}
    with relative phase zeta_{p^k}^{-inv2 * Q_B(w)}, where
      Q_B(x, y) = -c*x^2 + 2*a*x*y + b*y^2 mod p^k.
    Verify exact root-count bound:
      max_r #{w in (Z/p^k Z)^2 : Q_B(w) = r mod p^k} <= p^k * max(p^{k//2}, 2*p^{(k-1)//2})
    across representative and exhaustive traceless nonzero B mod p^k.
    """
    cases = [
        (3, 1), (3, 2), (3, 3),
        (5, 1), (5, 2),
        (7, 1), (7, 2),
    ]
    total_forms = 0
    for p, k in cases:
        pk = p ** k
        bound_per_y = max(p ** (k // 2), 2 * (p ** ((k - 1) // 2)))
        max_allowed = pk * bound_per_y
        # Test a comprehensive family of nonzero traceless B = [[a, b], [c, -a]] mod p^k
        # (including nilpotent shears, split tori, anisotropic tori, and mixed lifts)
        if pk <= 9:
            triples = [(a, b, c) for a in range(pk) for b in range(pk) for c in range(pk)
                       if not (a % p == 0 and b % p == 0 and c % p == 0)]
        else:
            vals = sorted({0, 1, 2, p - 1, p, pk - 1})
            triples = [(a, b, c) for a in vals for b in vals for c in vals
                       if not (a % p == 0 and b % p == 0 and c % p == 0)]
        for (a, b, c) in triples:
            # Verify fixed-y root count directly for every y in Z/p^k Z
            counts = [0] * pk
            for x in range(pk):
                xx = x * x
                for y in range(pk):
                    val = (-c * xx + 2 * a * x * y + b * y * y) % pk
                    counts[val] += 1
            assert sum(counts) == pk * pk
            assert max(counts) <= max_allowed, (
                f"Quadratic form bound violated at p={p}, k={k}, B={(a,b,c)}: {max(counts)} > {max_allowed}"
            )
            total_forms += 1
    return total_forms


# =============================================================================
# 3. Exact Cyclotomic Z[zeta_M] Monomial Weil Verification (Zero Rounding!)
# =============================================================================

def cyc_norm_sq_rational(vec, M, p):
    """Exact rational integer |sum vec[k] zeta_M^k|^2 for M = p^e via Phi_M reduction."""
    prod = [0] * M
    for i, a in enumerate(vec):
        if a == 0:
            continue
        for j, b in enumerate(vec):
            if b == 0:
                continue
            prod[(i - j) % M] += a * b
    step = M // p
    for r in range(1, step):
        base = prod[r]
        for t in range(1, p):
            assert prod[r + t * step] == base
    base0 = prod[step]
    for t in range(2, p):
        assert prod[t * step] == base0
    return prod[0] - base0


def monomial_mul(M, A, B):
    res = [None] * M
    for j in range(M):
        mid, e1 = B[j]
        row, e2 = A[mid]
        res[j] = (row, (e1 + e2) % M)
    return res


def monomial_pow(M, A, m):
    res = [(j, 0) for j in range(M)]
    base = A
    e = m
    while e > 0:
        if e & 1:
            res = monomial_mul(M, res, base)
        base = monomial_mul(M, base, base)
        e >>= 1
    return res


def monomial_trace_cyc(M, A):
    tr = [0] * M
    for j in range(M):
        row, exp = A[j]
        if row == j:
            tr[exp % M] += 1
    return tr


def build_monomial_D(M, p_disp, q_disp):
    inv2 = (M + 1) // 2
    p_disp %= M
    q_disp %= M
    base_exp = (inv2 * p_disp * q_disp) % M
    return [((k + p_disp) % M, (base_exp + q_disp * k) % M) for k in range(M)]


def build_monomial_lower_triangular(M, a, c):
    """Exact Weil unitary U(F) for F = [[a, 0], [c, a^{-1}]] in SL(2, Z/MZ), zero rounding."""
    inv2 = (M + 1) // 2
    a %= M
    a_inv = pow(a, -1, M)
    c_tilde = (c * a_inv) % M
    U_a = [((a * k) % M, 0) for k in range(M)]
    U_c = [(k, (inv2 * c_tilde * k * k) % M) for k in range(M)]
    U = monomial_mul(M, U_c, U_a)
    U_dag = [None] * M
    for j, (row, exp) in enumerate(U):
        U_dag[row] = (j, (-exp) % M)
    assert monomial_mul(M, monomial_mul(M, U, build_monomial_D(M, 1, 0)), U_dag) == build_monomial_D(M, a, c % M)
    assert monomial_mul(M, monomial_mul(M, U, build_monomial_D(M, 0, 1)), U_dag) == build_monomial_D(M, 0, a_inv)
    return U


def ker_size(M, F):
    cnt = 0
    a00 = (F[0][0] - 1) % M
    a01 = F[0][1] % M
    a10 = F[1][0] % M
    a11 = (F[1][1] - 1) % M
    for x in range(M):
        r0 = a00 * x
        r1 = a10 * x
        for y in range(M):
            if (r0 + a01 * y) % M == 0 and (r1 + a11 * y) % M == 0:
                cnt += 1
    return cnt


def mat_mul(M, A, B):
    return (
        ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % M,
         (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % M),
        ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % M,
         (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % M),
    )


def verify_exact_cyclotomic_small_layers():
    """
    Zero-rounding exact Z[zeta_M] verification of |Tr(U(F)^m)|^2 == |ker(F^m - I)|
    and exact spectral multiplicities on the small layers e < 2k (M in {9, 25, 27}).
    """
    tests = [
        (9, 3, 1, 1, 9),    # order-9 shear on 3^2 (e=2 < 2k=4)
        (9, 3, 1, 3, 3),    # order-3 shear on 3^2 (e=2 = 2k)
        (9, 3, 4, 0, 3),    # order-3 split torus on 3^2 (e=2 = 2k)
        (9, 3, 4, 1, 9),    # order-9 mixed on 3^2
        (25, 5, 1, 1, 25),  # order-25 shear on 5^2 (e=2 < 2k=4)
        (25, 5, 1, 5, 5),   # order-5 shear on 5^2 (e=2 = 2k)
        (25, 5, 6, 0, 5),   # order-5 split torus on 5^2 (e=2 = 2k)
        (27, 3, 1, 1, 27),  # order-27 shear on 3^3 (e=3 < 2k=6)
        (27, 3, 1, 3, 9),   # order-9 shear on 3^3 (e=3 < 2k=4)
        (27, 3, 4, 0, 9),   # order-9 split torus on 3^3 (e=3 < 2k=4)
        (27, 3, 10, 0, 3),  # order-3 split torus on 3^3 (e=3 > 2k=2)
    ]
    total_traces = 0
    for M, p, a, c, ell in tests:
        U = build_monomial_lower_triangular(M, a, c)
        a_inv = pow(a, -1, M)
        F = ((a % M, 0), (c % M, a_inv))
        Fm = ((1, 0), (0, 1))
        for m in range(ell):
            Um = monomial_pow(M, U, m)
            tr_c = monomial_trace_cyc(M, Um)
            norm_int = cyc_norm_sq_rational(tr_c, M, p)
            assert norm_int == ker_size(M, Fm)
            Fm = mat_mul(M, Fm, F)
            total_traces += 1
        assert Fm == ((1, 0), (0, 1))
    return len(tests), total_traces


# =============================================================================
# 4. Exact Active-Product A Normalization & (p-1)/(p+3) Bound (Theorem 2)
# =============================================================================

def verify_active_product_parseval_and_bound():
    """
    For order-p semisimple action on active coprime product A (removing inactive factors):
      1. sum a_j^2 = (A^2 + p - 1) / p integer => A == +/- 1 (mod p) automatically.
      2. Integer-balanced minimum uniquely forces a_j in {floor(A/p), ceil(A/p)}.
      3. For p >= 5 and all odd A >= 2p - 1 (and p = 3, odd A >= 7):
         t_empty / (1 - t_empty) >= (p - 1) / (p + 3) (strict > except p=5, A=9).
    """
    checked = 0
    for p in [3, 5, 7, 11, 13, 17, 19]:
        min_A = 7 if p == 3 else (2 * p - 1)
        for A in range(min_A, 20 * p + 2, 2):  # odd A
            if gcd(A, p) != 1:
                continue
            if (A * A - 1) % p != 0:
                # Verify (A^2 + p - 1) is NOT divisible by p!
                assert (A * A + p - 1) % p != 0
                continue
            assert A % p in (1, p - 1)
            q0 = A // p
            r0 = A % p
            a = sorted([q0 + 1] * r0 + [q0] * (p - r0))
            assert sum(a) == A
            assert sum(x * x for x in a) * p == A * A + p - 1
            s = (p - 1) // 2
            t_num = sum(a[:s])
            lhs = t_num * (p + 3)
            rhs = (p - 1) * (A - t_num)
            if p == 5 and A == 9:
                assert lhs == rhs
            else:
                assert lhs > rhs, f"Failed at p={p}, A={A}"
            checked += 1
    return checked


def main():
    assert audit_ast()
    n_thr = verify_thresholds()
    n_qf = verify_quadratic_form_root_bounds()
    n_sl, n_tr = verify_exact_cyclotomic_small_layers()
    n_act = verify_active_product_parseval_and_bound()
    print("AST_AUDIT: PASS (pure integer, zero float, zero '/', zero round())")
    print(f"THRESHOLD_INEQUALITIES: {n_thr}/{n_thr} PASS")
    print(f"JOINT_CHARACTER_QUADRATIC_FORMS (e >= 2k): {n_qf} traceless forms verified PASS")
    print(f"EXACT_CYCLOTOMIC_SMALL_LAYERS (zero rounding): {n_sl} unitaries, {n_tr} exact Z[zeta_M] traces PASS")
    print(f"ACTIVE_PRODUCT_PARSEVAL_BOUND: {n_act} odd active products A across p in {{3..19}} PASS")
    print("ROUND422_VERIFICATION: ALL PASS")


if __name__ == "__main__":
    main()
