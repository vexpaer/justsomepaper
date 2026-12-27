#!/usr/bin/env python3
"""
Standalone pure-integer, AST-audited certificate for Round 304:
  Parity-Boosted Even-Order Torus Equidistribution for Weyl-Heisenberg SIC
  Stabilizers: Sharp L^1 Laws and Pure-Integer Fejer-Riesz Certificates
  Past 4.29 (C_4), 6.65 (C_6), and 9.15 (C_8) Across All Eigenspaces.

Zero float()/complex(), zero float literals, zero forbidden numerical libraries.
"""

import ast


# ---------------------------------------------------------------------------
# 0. AST Self-Audit
# ---------------------------------------------------------------------------
FORBIDDEN_MODULES = {
    "math", "cmath", "numpy", "scipy", "random",
    "mpmath", "decimal", "fractions", "statistics",
}
FORBIDDEN_CALLS = {"float", "complex"}


def ast_self_audit(path):
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root not in FORBIDDEN_MODULES, f"Forbidden import: {root}"
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                assert root not in FORBIDDEN_MODULES, f"Forbidden import: {root}"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), f"Float/complex literal: {node.value}"
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in FORBIDDEN_CALLS, f"Forbidden call: {node.func.id}"
    return True


def igcd(a, b):
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def fmt_rat(num, den, digits=6):
    scale = 10 ** digits
    val = (num * scale) // den
    return f"{val // scale}.{val % scale:0{digits}d}"


def admissible_part(n, mod_n):
    """Return the {q === +-1 (mod mod_n)}-part of |n| (odd primes only)."""
    n = abs(n)
    assert n > 0
    res = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                if d > 2 and (d % mod_n == 1 or d % mod_n == mod_n - 1):
                    res *= d
                n //= d
        d += 1 if d == 2 else 2
    if n > 2 and (n % mod_n == 1 or n % mod_n == mod_n - 1):
        res *= n
    return res


# ---------------------------------------------------------------------------
# 1. Pure-Integer Fejer-Riesz SOS Verification
# ---------------------------------------------------------------------------
D_C = 100000
D_Q = 100000

C4_C  = [48276, 40367, 18107, -8755, 1657, 1643, -1758, 497, 500, -608, 169, 190, -186]
C4_QM = [10554, -17535, 21583, -19793, 13025, -4601, -1665, 3677, -2024, -612, 1665, -564, -881]
C4_QP = [35605, 69787, 43617, -3687, -8091, 5140, 440, -2763, 1784, 65, -969, 779, -261]

P4_A = [65273, 42180, -7643, 2393, -2110]
P4_Q = [31357, -51117, 49319, -19510, -5342, 6804, 166, -5484, -3364]

P6_A = [66357, 45218, -6925, 2101, -3716, -1246, -1695]
P6_Q = [31525, -47653, 53034, -19783, -2953, 8565, -98, -6079, -3079, -287, -3596, -4063, -2688]


def verify_fejer_riesz_c4():
    """
    Verify in exact integer denominator 3 * D_Q^2 = 3 * 10^10:
      Q_12(theta) - (1/3 + 2/3 cos theta) = |q_-(e^{i*theta})|^2 + Delta_-(theta) >= 0,
      Q_12(theta) + (1/3 + 2/3 cos theta) = |q_+(e^{i*theta})|^2 + Delta_+(theta) >= 0.
    """
    K = len(C4_C) - 1
    assert D_C == D_Q
    # Common denominator = 3 * D_Q^2
    # C4_C[m] / D_C = (3 * D_Q * C4_C[m]) / (3 * D_Q^2)
    # 1/3 = D_Q^2 / (3 * D_Q^2), 2/3 = 2 * D_Q^2 / (3 * D_Q^2)
    # |Q/D_Q|^2 coeff m: (3 * sum Q_j Q_{j+m} * (1 if m==0 else 2)) / (3 * D_Q^2)
    margins = []
    for sgn, Q in ((-1, C4_QM), (1, C4_QP)):
        deltas = []
        for m in range(K + 1):
            target_m = 3 * D_Q * C4_C[m]
            if m == 0:
                target_m += sgn * D_Q * D_Q
            elif m == 1:
                target_m += sgn * 2 * D_Q * D_Q
            q_m = sum(Q[j] * Q[j + m] for j in range(K + 1 - m))
            if m > 0:
                q_m *= 2
            q_m *= 3
            deltas.append(target_m - q_m)
        margin = deltas[0] - sum(abs(x) for x in deltas[1:])
        assert margin > 0, f"C4 Fejer-Riesz margin <= 0: {margin}"
        margins.append(margin)
    return margins


def verify_fejer_riesz_even(A_coeffs, Q_coeffs):
    """
    Verify in exact integer denominator D_Q^2 = 10^10:
      P_D(cos phi) - cos phi = |q(e^{i*phi})|^2 + Delta(phi) >= 0.
    By evenness of P_D, P_D(cos phi) + cos phi >= 0 follows automatically!
    """
    D = len(A_coeffs) - 1
    M = 2 * D
    assert len(Q_coeffs) == M + 1
    deltas = []
    for m in range(M + 1):
        target_m = 0
        if m == 0:
            target_m = D_Q * A_coeffs[0]
        elif m == 1:
            target_m = -(D_Q * D_Q)
        elif m % 2 == 0:
            target_m = D_Q * A_coeffs[m // 2]
        q_m = sum(Q_coeffs[j] * Q_coeffs[j + m] for j in range(M + 1 - m))
        if m > 0:
            q_m *= 2
        deltas.append(target_m - q_m)
    margin = deltas[0] - sum(abs(x) for x in deltas[1:])
    assert margin > 0, f"P_{D} Fejer-Riesz margin <= 0: {margin}"
    return margin


# ---------------------------------------------------------------------------
# 2. Exact Symbolic Laurent-Polynomial Expansion of P_D(X_6) and P_D(X_8)
# ---------------------------------------------------------------------------
def cheb_even_poly_coeffs(A_coeffs):
    """
    Convert sum_{d=0}^D A_coeffs[d] * T_{2d}(x) into exact integer monomial
    coefficients M_coeffs[k] for x^{2k} (k = 0..D), keeping denominator D_C!
    """
    D = len(A_coeffs) - 1
    # T_0 = 1, T_1 = x, T_{n+1} = 2x T_n - T_{n-1}
    T = [[1], [0, 1]]
    for _ in range(2, 2 * D + 1):
        prev1 = T[-1]
        prev2 = T[-2]
        nxt = [0] * (len(prev1) + 1)
        for i, c in enumerate(prev1):
            nxt[i + 1] += 2 * c
        for i, c in enumerate(prev2):
            nxt[i] -= c
        T.append(nxt)
    M = [0] * (D + 1)
    for d in range(D + 1):
        for deg, c in enumerate(T[2 * d]):
            if c != 0:
                assert deg % 2 == 0
                M[deg // 2] += A_coeffs[d] * c
    return M


def laurent_mul(P, Q):
    res = {}
    for k1, v1 in P.items():
        if v1 == 0:
            continue
        for k2, v2 in Q.items():
            if v2 == 0:
                continue
            k = tuple(a + b for a, b in zip(k1, k2))
            res[k] = res.get(k, 0) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def laurent_add_scaled(acc, P, scale):
    for k, v in P.items():
        acc[k] = acc.get(k, 0) + v * scale


def eval_C6_symbolic(A_coeffs):
    """
    Exact symbolic expansion of P_D(X_6(theta, alpha)) where
      5 * X_6 = 1 + e^{i*theta} + e^{-i*theta} + e^{i*(3*theta - alpha)} + e^{-i*(3*theta - alpha)}.
    Keys are (m_theta, m_alpha).
    Common denominator is D_C * 5^(2D).
    Note: flipping eps_s = -1 is identical to shifting alpha -> alpha + pi and theta -> theta + pi,
    so taking sum |coeff| over all m_alpha for each m_theta gives a 100% phase- and sign-uniform bound!
    """
    D = len(A_coeffs) - 1
    M = cheb_even_poly_coeffs(A_coeffs)
    X5 = {(0, 0): 1, (1, 0): 1, (-1, 0): 1, (3, -1): 1, (-3, 1): 1}
    X5_sq = laurent_mul(X5, X5)
    pows = [{(0, 0): 1}]
    for _ in range(1, D + 1):
        pows.append(laurent_mul(pows[-1], X5_sq))
    total = {}
    den = D_C * (5 ** (2 * D))
    for k in range(D + 1):
        laurent_add_scaled(total, pows[k], M[k] * (5 ** (2 * (D - k))))
    # Constant-in-theta bound (uniform over all alpha): sum_{m_alpha} |total[(0, m_alpha)]|
    I_num = sum(abs(v) for (mt, ma), v in total.items() if mt == 0)
    # Nonzero-in-theta discrepancy S_6: sum_{mt != 0} |v| * admissible_part(mt, 6)
    S_num = 0
    nz_modes = 0
    for (mt, ma), v in total.items():
        if mt != 0:
            nz_modes += 1
            S_num += abs(v) * admissible_part(mt, 6)
    return I_num, S_num, den, nz_modes


def eval_C8_symbolic(A_coeffs):
    """
    Exact symbolic expansion of P_D(X_8(u, v, alpha)) where
      7 * X_8 = 1 + e^{iu} + e^{-iu} + e^{iv} + e^{-iv} + e^{i(u - 2v - alpha)} + e^{-i(u - 2v - alpha)}.
    Keys are (m_u, m_v, m_alpha).
    Common denominator is D_C * 7^(2D).
    Every nonzero (m_u, m_v) has frequency m_u * t_1 + m_v * t_2 = m_u + m_v*(sqrt(2) - 1)
    with exact Pell field norm |(m_u - m_v)^2 - 2 * m_v^2| > 0!
    """
    D = len(A_coeffs) - 1
    M = cheb_even_poly_coeffs(A_coeffs)
    X7 = {
        (0, 0, 0): 1,
        (1, 0, 0): 1, (-1, 0, 0): 1,
        (0, 1, 0): 1, (0, -1, 0): 1,
        (1, -2, -1): 1, (-1, 2, 1): 1,
    }
    X7_sq = laurent_mul(X7, X7)
    pows = [{(0, 0, 0): 1}]
    for _ in range(1, D + 1):
        pows.append(laurent_mul(pows[-1], X7_sq))
    total = {}
    den = D_C * (7 ** (2 * D))
    for k in range(D + 1):
        laurent_add_scaled(total, pows[k], M[k] * (7 ** (2 * (D - k))))
    I_num = sum(abs(v) for (mu, mv, ma), v in total.items() if mu == 0 and mv == 0)
    S_num = 0
    nz_modes = 0
    for (mu, mv, ma), v in total.items():
        if mu != 0 or mv != 0:
            nz_modes += 1
            pell_norm = abs((mu - mv) * (mu - mv) - 2 * mv * mv)
            assert pell_norm > 0
            S_num += abs(v) * admissible_part(pell_norm, 8)
    return I_num, S_num, den, nz_modes


def cap_bound_rat(I_num, S_num, den, A):
    """Exact rational lower bound on A/Q > (1 - 1/A)^2 / (I + S/A)^2 = (A - 1)^2 * den^2 / (A * I_num + S_num)^2."""
    num = (A - 1) * (A - 1) * den * den
    den_b = (A * I_num + S_num) * (A * I_num + S_num)
    return num, den_b


def find_min_A_for_target(I_num, S_num, den, target_num, target_den):
    # Binary search smallest integer A >= 3 where (A-1)^2 * den^2 / (A*I_num + S_num)^2 > target_num / target_den
    lo, hi = 3, 10 ** 9
    while lo < hi:
        mid = (lo + hi) // 2
        n, d = cap_bound_rat(I_num, S_num, den, mid)
        if n * target_den > target_num * d:
            hi = mid
        else:
            lo = mid + 1
    return lo


# ---------------------------------------------------------------------------
# 3. Matrix Cayley Power-Law Sanity Checks for C_4, C_6, C_8
# ---------------------------------------------------------------------------
def mat_mul(X, Y, A):
    return [
        [(X[0][0]*Y[0][0] + X[0][1]*Y[1][0]) % A, (X[0][0]*Y[0][1] + X[0][1]*Y[1][1]) % A],
        [(X[1][0]*Y[0][0] + X[1][1]*Y[1][0]) % A, (X[1][0]*Y[0][1] + X[1][1]*Y[1][1]) % A],
    ]


def verify_even_cayley():
    # C_4: F = [[0,-1],[1,0]] mod A (A=5, 7, 15): F^2 = -I, F^4 = I
    for A in (5, 7, 15):
        F = [[0, A - 1], [1, 0]]
        F2 = mat_mul(F, F, A)
        assert F2 == [[A - 1, 0], [0, A - 1]]
    # C_6: F = [[0,-1],[1,1]] mod A (A=7, 35): F^3 = -I, (I+F^2)(I+F)^{-1} = (1/3)*(I+F) -> 3*(I+F^2) == (I+F)^2
    for A in (7, 35):
        F = [[0, A - 1], [1, 1]]
        I = [[1, 0], [0, 1]]
        F2 = mat_mul(F, F, A)
        F3 = mat_mul(F2, F, A)
        assert F3 == [[A - 1, 0], [0, A - 1]]
        lhs = [[(3 * (I[i][j] + F2[i][j])) % A for j in range(2)] for i in range(2)]
        IpF = [[(I[i][j] + F[i][j]) % A for j in range(2)] for i in range(2)]
        rhs = mat_mul(IpF, IpF, A)
        assert lhs == rhs
    # C_8: tau^2 === 2 (mod A) for A in {7, 17, 119}; t_1 = 1, t_2 = tau - 1, t_3 = 3 - 2*tau = 1 - 2*t_2
    for A, tau in ((7, 3), (17, 6), (119, 108)):
        assert (tau * tau - 2) % A == 0
        F = [[0, A - 1], [1, tau]]
        I = [[1, 0], [0, 1]]
        F2 = mat_mul(F, F, A)
        F3 = mat_mul(F2, F, A)
        F4 = mat_mul(F3, F, A)
        assert F4 == [[A - 1, 0], [0, A - 1]]
        t2 = (tau - 1) % A
        t3 = (3 - 2 * tau) % A
        assert t3 == (1 - 2 * t2) % A
        # Check (I + F^k) == t_k * (I + F) * Q_k for k = 2, 3
        IpF = [[(I[i][j] + F[i][j]) % A for j in range(2)] for i in range(2)]
        Q2 = IpF
        Q3 = [[(I[i][j] + F[i][j] + F2[i][j]) % A for j in range(2)] for i in range(2)]
        for k, Fk, Qk, tk in ((2, F2, Q2, t2), (3, F3, Q3, t3)):
            lhs = [[(I[i][j] + Fk[i][j]) % A for j in range(2)] for i in range(2)]
            prod = mat_mul(IpF, Qk, A)
            rhs = [[(tk * prod[i][j]) % A for j in range(2)] for i in range(2)]
            assert lhs == rhs


def main():
    assert ast_self_audit(__file__)
    print("[PASS] AST self-audit: zero float/complex, zero forbidden imports.")

    verify_even_cayley()
    print("[PASS] Matrix Cayley power laws verified for C_4 (A=5,7,15), C_6 (A=7,35), C_8 (A=7,17,119; t_3=1-2*t_2).")

    m_c4_minus, m_c4_plus = verify_fejer_riesz_c4()
    m_p4 = verify_fejer_riesz_even(P4_A, P4_Q)
    m_p6 = verify_fejer_riesz_even(P6_A, P6_Q)
    print(f"[PASS] Fejer-Riesz SOS margins strictly positive:")
    print(f"       C_4 (K=12, den 3*10^10): margin_- = {m_c4_minus}, margin_+ = {m_c4_plus}")
    print(f"       P_4 (deg 8, den 10^10):  margin   = {m_p4}")
    print(f"       P_6 (deg 12, den 10^10): margin   = {m_p6}")

    # --- C_4 bounds (all odd A >= 3; odd part of m is admissible since every odd prime is === +-1 mod 4!) ---
    I4_num = C4_C[0]
    S4_num = sum(abs(C4_C[m]) * admissible_part(m, 4) for m in range(1, len(C4_C)))
    n4_asymp, d4_asymp = D_C * D_C, I4_num * I4_num
    n4_1024, d4_1024 = cap_bound_rat(I4_num, S4_num, D_C, 1024)
    a4_gt_pi = find_min_A_for_target(I4_num, S4_num, D_C, 247, 100)
    a4_gt_4 = find_min_A_for_target(I4_num, S4_num, D_C, 4, 1)
    print(f"\n=== ORDER 4 (C_4, S^1, ALL ODD A >= 3, ALL 4 EIGENSPACES) ===")
    print(f"  K=12 (12 nz modes): I_4 = {fmt_rat(I4_num, D_C)}, S_4 = {fmt_rat(S4_num, D_C)}")
    print(f"  > 2.47 (> pi^2/4) for A >= {a4_gt_pi}, > 4.0 for A >= {a4_gt_4}, @1024 > {fmt_rat(n4_1024, d4_1024)}, asymp > {fmt_rat(n4_asymp, d4_asymp)}")

    # --- C_6 bounds (gcd(A,6)=1, all 6 eigenspaces, uniform over all alpha) ---
    print(f"\n=== ORDER 6 (C_6, S^1, gcd(A,6)=1, ALL 6 EIGENSPACES, PHASE-UNIFORM) ===")
    for label, A_c in (("P_4 (deg 8)", P4_A), ("P_6 (deg 12)", P6_A)):
        I6_num, S6_num, den6, nz6 = eval_C6_symbolic(A_c)
        n_as, d_as = den6 * den6, I6_num * I6_num
        n_1k, d_1k = cap_bound_rat(I6_num, S6_num, den6, 1024)
        a_gt_5 = find_min_A_for_target(I6_num, S6_num, den6, 5, 1)
        a_gt_6 = find_min_A_for_target(I6_num, S6_num, den6, 6, 1)
        print(f"  {label} ({nz6} nz modes): I_6 <= {fmt_rat(I6_num, den6)}, S_6 = {fmt_rat(S6_num, den6)}")
        print(f"    > 5.0 for A >= {a_gt_5}, > 6.0 for A >= {a_gt_6}, @1024 > {fmt_rat(n_1k, d_1k)}, asymp > {fmt_rat(n_as, d_as)}")

    # --- C_8 bounds (gcd(A,8)=1, T^2 over Q(sqrt(2)), all 8 eigenspaces, phase-uniform) ---
    print(f"\n=== ORDER 8 (C_8, T^2 over Q(sqrt(2)), gcd(A,8)=1, ALL 8 EIGENSPACES, PHASE-UNIFORM) ===")
    for label, A_c in (("P_4 (deg 8)", P4_A), ("P_6 (deg 12)", P6_A)):
        I8_num, S8_num, den8, nz8 = eval_C8_symbolic(A_c)
        n_as, d_as = den8 * den8, I8_num * I8_num
        n_1k, d_1k = cap_bound_rat(I8_num, S8_num, den8, 1024)
        a_gt_7 = find_min_A_for_target(I8_num, S8_num, den8, 7, 1)
        a_gt_8 = find_min_A_for_target(I8_num, S8_num, den8, 8, 1)
        print(f"  {label} ({nz8} nz modes): I_8 <= {fmt_rat(I8_num, den8)}, S_8 = {fmt_rat(S8_num, den8)}")
        print(f"    > 7.0 for A >= {a_gt_7}, > 8.0 for A >= {a_gt_8}, @1024 > {fmt_rat(n_1k, d_1k)}, asymp > {fmt_rat(n_as, d_as)}")

    print("\nALL ROUND 304 CHECKS PASSED SUCCESSFULLY (PURE-INTEGER, ZERO FLOATS).")


if __name__ == "__main__":
    main()
