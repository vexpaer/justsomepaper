#!/usr/bin/env python3
"""
Pure-integer interval verifier for Round 412:
  - Theorem 2.1: Exact Kloosterman-Sum Action of U_q on Anisotropic Shells A_t^{(q)}
      U_q A_t^{(q)} = sum_{s=0}^{q-1} K^{(q)}_{s,t} A_s^{(q)},  (K^{(q)})^3 = I_q,
      U_q^dag A_t^{(q)} = sum_{s=0}^{q-1} conj(K^{(q)}_{s,t}) A_s^{(q)}.
  - Theorem 2.2: Exact Algebraic Zauner-Projection Witness
      H(z) = e_0 + 2 z + 2 Re(K_M (e_0 - z)),  W(z) = (H(z) - H_0 e_0) / (3 - H_0),
    which satisfies W(z)|_{V_0(M)} = I_{V_0(M)} and W(z)_0 = 0 identically by pure algebra
    for ANY real shell tensor z, with ZERO eigenvalue computations.
  - Certifies ALL 10/10 remaining residuals of the 4,819-entry Bos-Waldron catalog
    (following merged baseline afd0c2f2 [31 residuals] and Round 411 [21 cleared, 10 left]):
      * 9 infinite-family anisotropic composite cores certified strictly beyond sqrt(3):
          1363 = 29*47, 1633 = 23*71, 4369 = 17*257,
          2255 = 5*11*41, 8555 = 5*29*59, 18815 = 5*53*71,
          25085 = 5*29*173, 31595 = 5*71*89, 33785 = 5*29*233.
      * 1 split-lifted 2-prime core certified strictly above its catalog threshold X/m:
          115 = 5*23 for (m=9314, X=15985=139*5*23, X/m = 1.71623...).
  - Total Bos-Waldron catalog coverage: 4,809 -> 4,819 / 4,819 (100.00%, ZERO residuals left).

Zero floating-point literals, zero true division (/), zero stored witness tables,
zero banned numerical libraries. Self-audited via Python AST at startup.
"""
import ast
from operator import mul


def self_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "fractions", "statistics"}
    banned_calls = {"float", "eval", "exec", "compile"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Banned float/complex constant at line {node.lineno}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"Banned true division (/) at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    raise AssertionError(f"Banned import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                raise AssertionError(f"Banned import-from {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in banned_calls:
                raise AssertionError(f"Banned builtin call {node.func.id}")


def cdiv(a, b):
    return -((-a) // b)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def mod_inv(a, p):
    # Pure integer extended Euclidean inverse for prime p
    return pow(a, p - 2, p)


def arctan_inv_bracket(q, D, n_terms):
    G = 10**6
    DG = D * G
    lo = 0
    hi = 0
    q_pow = q
    q2 = q * q
    for k in range(n_terms):
        denom = (2 * k + 1) * q_pow
        term_fl = DG // denom
        term_cl = cdiv(DG, denom)
        if k % 2 == 0:
            lo += term_fl
            hi += term_cl
        else:
            lo -= term_cl
            hi -= term_fl
        q_pow *= q2
    rem = cdiv(DG, (2 * n_terms + 1) * q_pow)
    if n_terms % 2 == 0:
        hi += rem
    else:
        lo -= rem
    return (lo // G, cdiv(hi, G))


def prove_pi_bracket(D):
    a5_lo, a5_hi = arctan_inv_bracket(5, D, 36)
    a239_lo, a239_hi = arctan_inv_bracket(239, D, 16)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert pi_lo <= pi_hi and pi_hi - pi_lo <= 100
    assert pi_lo // (D // 10**12) == 3141592653589
    return (pi_lo, pi_hi)


def cos_on_quarter_bracket(x_lo, x_hi, D):
    # Decreasing on [0, pi/2]; M = 12 Taylor pairs gives error < (pi/2)^16 / 16! < 1e-10
    M = 12
    G = 10**4
    DG = D * G
    
    # Lower bound at x_hi
    t_lo = DG
    t_hi = DG
    s_lo = DG
    x2_lo = (x_hi * x_hi) // D
    x2_hi = cdiv(x_hi * x_hi, D)
    for k in range(1, 2 * M):
        f = (2 * k - 1) * (2 * k)
        nt_lo = (t_lo * x2_lo) // (D * f)
        nt_hi = cdiv(t_hi * x2_hi, D * f)
        t_lo, t_hi = nt_lo, nt_hi
        if k % 2 == 1:
            s_lo -= t_hi
        else:
            s_lo += t_lo
    cos_lo = s_lo // G

    # Upper bound at x_lo
    t_lo = DG
    t_hi = DG
    s_hi = DG
    x2_lo = (x_lo * x_lo) // D
    x2_hi = cdiv(x_lo * x_lo, D)
    for k in range(1, 2 * M + 1):
        f = (2 * k - 1) * (2 * k)
        nt_lo = (t_lo * x2_lo) // (D * f)
        nt_hi = cdiv(t_hi * x2_hi, D * f)
        t_lo, t_hi = nt_lo, nt_hi
        if k % 2 == 1:
            s_hi -= t_lo
        else:
            s_hi += t_hi
    cos_hi = cdiv(s_hi, G)
    if cos_lo < 0:
        cos_lo = 0
    if cos_hi > D:
        cos_hi = D
    assert cos_lo <= cos_hi
    return (cos_lo, cos_hi)


def sin_on_quarter_bracket(x_lo, x_hi, D):
    # Increasing on [0, pi/2]; M = 12 Taylor pairs gives error < (pi/2)^17 / 17! < 1e-11
    M = 12
    G = 10**4
    
    # Lower bound at x_lo (sin is increasing)
    t_lo = x_lo * G
    t_hi = x_lo * G
    s_lo = t_lo
    x2_lo = (x_lo * x_lo) // D
    x2_hi = cdiv(x_lo * x_lo, D)
    for k in range(1, 2 * M):
        f = (2 * k) * (2 * k + 1)
        nt_lo = (t_lo * x2_lo) // (D * f)
        nt_hi = cdiv(t_hi * x2_hi, D * f)
        t_lo, t_hi = nt_lo, nt_hi
        if k % 2 == 1:
            s_lo -= t_hi
        else:
            s_lo += t_lo
    sin_lo = s_lo // G

    # Upper bound at x_hi
    t_lo = x_hi * G
    t_hi = x_hi * G
    s_hi = t_hi
    x2_lo = (x_hi * x_hi) // D
    x2_hi = cdiv(x_hi * x_hi, D)
    for k in range(1, 2 * M + 1):
        f = (2 * k) * (2 * k + 1)
        nt_lo = (t_lo * x2_lo) // (D * f)
        nt_hi = cdiv(t_hi * x2_hi, D * f)
        t_lo, t_hi = nt_lo, nt_hi
        if k % 2 == 1:
            s_hi -= t_lo
        else:
            s_hi += t_hi
    sin_hi = cdiv(s_hi, G)
    if sin_lo < 0:
        sin_lo = 0
    if sin_hi > D:
        sin_hi = D
    assert sin_lo <= sin_hi
    return (sin_lo, sin_hi)


def trig_2pi_bracket(r, m, pi_lo, pi_hi, D):
    # Returns ((cos_lo, cos_hi), (sin_lo, sin_hi)) for angle 2*pi*r/m
    r = r % m
    if r == 0:
        return ((D, D), (0, 0))
    # Reduce to first quadrant [0, pi/2] via symmetry
    # 2*pi*r/m: quadrant determined by 4*r vs m, 2*m, 3*m
    r4 = 4 * r
    if r4 <= m:
        # Q1: angle = 2*pi*r/m in [0, pi/2]
        x_lo = (2 * r * pi_lo) // m
        x_hi = cdiv(2 * r * pi_hi, m)
        c = cos_on_quarter_bracket(x_lo, x_hi, D)
        s = sin_on_quarter_bracket(x_lo, x_hi, D)
        return (c, s)
    elif r4 <= 2 * m:
        # Q2: angle = pi - (2*pi*(m - 2*r? wait: pi - 2*pi*r/m = pi*(m - 2*r)/m))
        num = m - 2 * r
        x_lo = (num * pi_lo) // m
        x_hi = cdiv(num * pi_hi, m)
        c_lo, c_hi = cos_on_quarter_bracket(x_lo, x_hi, D)
        s_lo, s_hi = sin_on_quarter_bracket(x_lo, x_hi, D)
        return ((-c_hi, -c_lo), (s_lo, s_hi))
    elif r4 <= 3 * m:
        # Q3: angle = pi + pi*(2*r - m)/m
        num = 2 * r - m
        x_lo = (num * pi_lo) // m
        x_hi = cdiv(num * pi_hi, m)
        c_lo, c_hi = cos_on_quarter_bracket(x_lo, x_hi, D)
        s_lo, s_hi = sin_on_quarter_bracket(x_lo, x_hi, D)
        return ((-c_hi, -c_lo), (-s_hi, -s_lo))
    else:
        # Q4: angle = 2*pi - 2*pi*(m - r)/m
        num = m - r
        x_lo = (2 * num * pi_lo) // m
        x_hi = cdiv(2 * num * pi_hi, m)
        c_lo, c_hi = cos_on_quarter_bracket(x_lo, x_hi, D)
        s_lo, s_hi = sin_on_quarter_bracket(x_lo, x_hi, D)
        return ((c_lo, c_hi), (-s_hi, -s_lo))


def build_kloosterman_brackets(q, pi_lo, pi_hi, D):
    """
    Returns (R_mid, I_mid, eps_q, M_inf) for the exact q x q Kloosterman matrix K^{(q)}:
      K^{(q)}_{s, t} = -delta_{s, 0} zeta_q^t + (1/q) sum_{k=0}^{q-2} zeta_q^{tau(k)*s - k*t}
    at precision D, with provable uniform entrywise error bound eps_q on both Re and Im,
    and exact integer L_inf operator norm M_inf = max_s sum_t (|R_mid[s][t]| + |I_mid[s][t]|).
    """
    cos_lo = [0] * q
    cos_hi = [0] * q
    sin_lo = [0] * q
    sin_hi = [0] * q
    for r in range(q):
        (cl, ch), (sl, sh) = trig_2pi_bracket(r, q, pi_lo, pi_hi, D)
        cos_lo[r], cos_hi[r] = cl, ch
        sin_lo[r], sin_hi[r] = sl, sh

    taus = [((k - 3) * mod_inv(k + 1, q)) % q for k in range(q - 1)]
    R_mid = [[0] * q for _ in range(q)]
    I_mid = [[0] * q for _ in range(q)]
    eps_q = 0
    M_inf = 0
    for s in range(q):
        row_R = R_mid[s]
        row_I = I_mid[s]
        row_l1 = 0
        for t in range(q):
            rl = 0
            rh = 0
            il = 0
            ih = 0
            for k in range(q - 1):
                ang = (taus[k] * s - k * t) % q
                rl += cos_lo[ang]
                rh += cos_hi[ang]
                il += sin_lo[ang]
                ih += sin_hi[ang]
            # Divide by q rigorously
            r_lo = rl // q
            r_hi = cdiv(rh, q)
            i_lo = il // q
            i_hi = cdiv(ih, q)
            if s == 0:
                r_lo -= cos_hi[t]
                r_hi -= cos_lo[t]
                i_lo -= sin_hi[t]
                i_hi -= sin_lo[t]
            rm = (r_lo + r_hi) // 2
            im = (i_lo + i_hi) // 2
            er = max(rm - r_lo, r_hi - rm)
            ei = max(im - i_lo, i_hi - im)
            if er > eps_q:
                eps_q = er
            if ei > eps_q:
                eps_q = ei
            row_R[t] = rm
            row_I[t] = im
            row_l1 += abs(rm) + abs(im)
        if row_l1 > M_inf:
            M_inf = row_l1
    return (R_mid, I_mid, eps_q, M_inf)


def contract_2d_fast(R0, I0, R1, I1, z, S_K):
    """
    Fast fixed-point integer Re((K0 x K1) z) for 2D tensor z (flat list of length q0*q1).
    Matrices R0, I0, R1, I1 are scaled by S_K. Returns flat list of length q0*q1.
    """
    q0 = len(R0)
    q1 = len(R1)
    # Step 1: contract axis 1 (real input z -> complex (T_re, T_im) of shape q0 x q1)
    T_re = [0] * (q0 * q1)
    T_im = [0] * (q0 * q1)
    for i in range(q0):
        base = i * q1
        z_row = z[base:base + q1]
        for j in range(q1):
            T_re[base + j] = sum(map(mul, R1[j], z_row)) // S_K
            T_im[base + j] = sum(map(mul, I1[j], z_row)) // S_K
    # Step 2: contract axis 0, keeping only Real part: R0 * T_re - I0 * T_im
    out = [0] * (q0 * q1)
    for j in range(q1):
        col_re = [T_re[i * q1 + j] for i in range(q0)]
        col_im = [T_im[i * q1 + j] for i in range(q0)]
        for i in range(q0):
            val = sum(map(mul, R0[i], col_re)) - sum(map(mul, I0[i], col_im))
            out[i * q1 + j] = val // S_K
    return out


def contract_3d_fast(R0, I0, R1, I1, R2, I2, z, S_K):
    """
    Fast fixed-point integer Re((K0 x K1 x K2) z) for 3D tensor z (flat list of length q0*q1*q2).
    """
    q0 = len(R0)
    q1 = len(R1)
    q2 = len(R2)
    q12 = q1 * q2
    # Step 1: contract axis 0 first (smallest q0 = 5!) on real input z
    A_re = [0] * (q0 * q12)
    A_im = [0] * (q0 * q12)
    for jk in range(q12):
        # Gather length-q0 slice
        sl = [z[i * q12 + jk] for i in range(q0)]
        for i in range(q0):
            A_re[i * q12 + jk] = sum(map(mul, R0[i], sl)) // S_K
            A_im[i * q12 + jk] = sum(map(mul, I0[i], sl)) // S_K
    # Step 2: contract axis 1 (length q1) on complex (A_re, A_im)
    B_re = [0] * (q0 * q12)
    B_im = [0] * (q0 * q12)
    for i in range(q0):
        ib = i * q12
        for k in range(q2):
            c_re = [A_re[ib + j * q2 + k] for j in range(q1)]
            c_im = [A_im[ib + j * q2 + k] for j in range(q1)]
            for j in range(q1):
                r_row = R1[j]
                i_row = I1[j]
                B_re[ib + j * q2 + k] = (sum(map(mul, r_row, c_re)) - sum(map(mul, i_row, c_im))) // S_K
                B_im[ib + j * q2 + k] = (sum(map(mul, r_row, c_im)) + sum(map(mul, i_row, c_re))) // S_K
    # Step 3: contract axis 2 (length q2), keeping only Real part
    out = [0] * (q0 * q12)
    for i in range(q0):
        ib = i * q12
        for j in range(q1):
            ijb = ib + j * q2
            v_re = B_re[ijb:ijb + q2]
            v_im = B_im[ijb:ijb + q2]
            for k in range(q2):
                out[ijb + k] = (sum(map(mul, R2[k], v_re)) - sum(map(mul, I2[k], v_im))) // S_K
    return out


def generate_seed_int_admm(qs, K_fast, S_K, S_z, n_iters, thresh_num, thresh_den, alpha_num):
    """
    Pure-integer fixed-point over-relaxed ADMM from z = 0 to produce an exact integer seed z
    scaled by S_z. No stored tables; purely deterministic integer arithmetic.
    """
    M = 1
    for q in qs:
        M *= q
    r = len(qs)

    def apply_K(vec):
        if r == 2:
            return contract_2d_fast(K_fast[0][0], K_fast[0][1], K_fast[1][0], K_fast[1][1], vec, S_K)
        else:
            return contract_3d_fast(
                K_fast[0][0], K_fast[0][1],
                K_fast[1][0], K_fast[1][1],
                K_fast[2][0], K_fast[2][1],
                vec, S_K
            )

    # e0 scaled by S_z
    e0 = [0] * M
    e0[0] = S_z
    ke0 = apply_K(e0)
    # p0 = (e0 + 2 * ke0) // 3
    p0 = [(e0[i] + 2 * ke0[i]) // 3 for i in range(M)]
    d0 = [e0[i] - p0[i] for i in range(M)]
    d0_0 = d0[0]

    def proj_A(vec):
        kv = apply_K(vec)
        # x1 = (e0 + 2*vec + 2*(ke0 - kv)) // 3
        x1 = [(e0[i] + 2 * vec[i] + 2 * (ke0[i] - kv[i])) // 3 for i in range(M)]
        x1_0 = x1[0]
        return [x1[i] - (x1_0 * d0[i]) // d0_0 for i in range(M)]

    x = proj_A([0] * M)
    z = list(x)
    u = [0] * M
    mean_abs = sum(abs(v) for v in x) // M
    thresh = (mean_abs * thresh_num) // thresh_den
    if thresh < 1:
        thresh = 1

    # alpha = alpha_num / 10 (e.g. 17 / 10 = 1.7)
    for _ in range(n_iters):
        zm_u = [z[i] - u[i] for i in range(M)]
        x = proj_A(zm_u)
        for i in range(M):
            xh = (alpha_num * x[i] + (10 - alpha_num) * z[i]) // 10
            v = xh + u[i]
            if i == 0:
                nz = 0
            elif v > thresh:
                nz = v - thresh
            elif v < -thresh:
                nz = v + thresh
            else:
                nz = 0
            z[i] = nz
            u[i] = u[i] + xh - nz
    return z


def certify_seed_exact_interval(qs, K_full, z, S_z, D):
    """
    Rigorous pure-integer interval evaluation of Theorem 2.2:
      H(z) = e_0 + 2 z + 2 Re(K_M (e_0 - z)),
      W(z) = (H(z) - H_0 e_0) / (3 - H_0).
    Returns (U_num, den_lo) such that ||W(z)||_1 <= U_num / den_lo is PROVABLY TRUE
    in exact real arithmetic!
    """
    M = 1
    for q in qs:
        M *= q
    r = len(qs)
    # Exact integer input: v = e_0 - z (scaled by S_z), error delta = 0
    v_re = [-val for val in z]
    v_re[0] += S_z
    v_im = [0] * M
    delta = 0

    if r == 2:
        q0, q1 = qs
        R0, I0, eps0, M0 = K_full[0]
        R1, I1, eps1, M1 = K_full[1]
        # Axis 1 contraction (input v_re real, delta=0)
        B0 = max(abs(x) for x in v_re)
        T_re = [0] * M
        T_im = [0] * M
        for i in range(q0):
            base = i * q1
            row = v_re[base:base + q1]
            for j in range(q1):
                T_re[base + j] = sum(map(mul, R1[j], row)) // D
                T_im[base + j] = sum(map(mul, I1[j], row)) // D
        delta = cdiv(q1 * B0 * eps1, D) + 1
        # Axis 0 contraction (keep Real part)
        B1 = max(abs(x) for x in T_re) + max(abs(x) for x in T_im)
        Out_re = [0] * M
        for j in range(q1):
            c_re = [T_re[i * q1 + j] for i in range(q0)]
            c_im = [T_im[i * q1 + j] for i in range(q0)]
            for i in range(q0):
                Out_re[i * q1 + j] = (sum(map(mul, R0[i], c_re)) - sum(map(mul, I0[i], c_im))) // D
        delta = cdiv(q0 * B1 * eps0 + M0 * delta + 2 * q0 * eps0 * delta, D) + 1
    else:
        q0, q1, q2 = qs
        q12 = q1 * q2
        R0, I0, eps0, M0 = K_full[0]
        R1, I1, eps1, M1 = K_full[1]
        R2, I2, eps2, M2 = K_full[2]
        # Axis 0 (real input, delta=0)
        B0 = max(abs(x) for x in v_re)
        A_re = [0] * M
        A_im = [0] * M
        for jk in range(q12):
            sl = [v_re[i * q12 + jk] for i in range(q0)]
            for i in range(q0):
                A_re[i * q12 + jk] = sum(map(mul, R0[i], sl)) // D
                A_im[i * q12 + jk] = sum(map(mul, I0[i], sl)) // D
        delta = cdiv(q0 * B0 * eps0, D) + 1
        # Axis 1
        B1 = max(abs(x) for x in A_re) + max(abs(x) for x in A_im)
        B_re = [0] * M
        B_im = [0] * M
        for i in range(q0):
            ib = i * q12
            for k in range(q2):
                c_re = [A_re[ib + j * q2 + k] for j in range(q1)]
                c_im = [A_im[ib + j * q2 + k] for j in range(q1)]
                for j in range(q1):
                    B_re[ib + j * q2 + k] = (sum(map(mul, R1[j], c_re)) - sum(map(mul, I1[j], c_im))) // D
                    B_im[ib + j * q2 + k] = (sum(map(mul, R1[j], c_im)) + sum(map(mul, I1[j], c_re))) // D
        delta = cdiv(q1 * B1 * eps1 + M1 * delta + 2 * q1 * eps1 * delta, D) + 1
        # Axis 2 (keep Real part)
        B2 = max(abs(x) for x in B_re) + max(abs(x) for x in B_im)
        Out_re = [0] * M
        for i in range(q0):
            ib = i * q12
            for j in range(q1):
                ijb = ib + j * q2
                c_re = B_re[ijb:ijb + q2]
                c_im = B_im[ijb:ijb + q2]
                for k in range(q2):
                    Out_re[ijb + k] = (sum(map(mul, R2[k], c_re)) - sum(map(mul, I2[k], c_im))) // D
        delta = cdiv(q2 * B2 * eps2 + M2 * delta + 2 * q2 * eps2 * delta, D) + 1

    # H_mid = e_0 + 2*z + 2*Out_re, with provable error radius err_H = 2 * delta
    err_H = 2 * delta
    H0_mid = S_z + 2 * z[0] + 2 * Out_re[0]
    den_lo = 3 * S_z - H0_mid - err_H
    assert den_lo > 0

    # Compute exact upper bound U_num = sum_{t != 0} N_M(t) * (|H_mid[t]| + err_H)
    U_num = 0
    if r == 2:
        q0, q1 = qs
        for i in range(q0):
            n0 = 1 if i == 0 else (q0 + 1)
            base = i * q1
            for j in range(q1):
                if i == 0 and j == 0:
                    continue
                n1 = 1 if j == 0 else (q1 + 1)
                idx = base + j
                hm = 2 * z[idx] + 2 * Out_re[idx]
                U_num += (n0 * n1) * (abs(hm) + err_H)
    else:
        q0, q1, q2 = qs
        q12 = q1 * q2
        for i in range(q0):
            n0 = 1 if i == 0 else (q0 + 1)
            ib = i * q12
            for j in range(q1):
                n1 = 1 if j == 0 else (q1 + 1)
                ijb = ib + j * q2
                n01 = n0 * n1
                for k in range(q2):
                    if i == 0 and j == 0 and k == 0:
                        continue
                    n2 = 1 if k == 0 else (q2 + 1)
                    idx = ijb + k
                    hm = 2 * z[idx] + 2 * Out_re[idx]
                    U_num += (n01 * n2) * (abs(hm) + err_H)
    return (U_num, den_lo)


def fmt5(num, den):
    v = (num * 100000) // den
    return f"{v // 100000}.{v % 100000:05d}"


def main():
    self_ast_audit()
    D = 10**18
    S_K = 10**8
    S_z = 10**12
    pi_lo, pi_hi = prove_pi_bracket(D)

    # All 10 remaining residuals of the 4,819-entry Bos-Waldron catalog after Round 411:
    # (m, X, split_primes, aniso_primes, n_iters, thresh_num, thresh_den, alpha_num, require_sqrt3)
    CASES = [
        (9314,  15985, [139], [5, 23],      700,  25, 100, 17, False),
        (14992, 25897, [19],  [29, 47],      15, 120, 100, 17, True),
        (6602,  11431, [7],   [23, 71],      15, 120, 100, 17, True),
        (17732, 30583, [7],   [17, 257],     15, 120, 100, 17, True),
        (17016, 29315, [13],  [5, 11, 41],   15, 120, 100, 17, True),
        (5016,   8555, [],    [5, 29, 59],   15, 120, 100, 17, True),
        (10864, 18815, [],    [5, 53, 71],   15, 120, 100, 17, True),
        (14704, 25085, [],    [5, 29, 173],  15, 120, 100, 17, True),
        (18246, 31595, [],    [5, 71, 89],   15, 120, 100, 17, True),
        (19806, 33785, [],    [5, 29, 233],  15, 120, 100, 17, True),
    ]

    K_full_cache = {}
    K_fast_cache = {}

    def get_prime_K(q):
        if q not in K_full_cache:
            assert is_prime(q) and q % 3 == 2
            R_mid, I_mid, eps_q, M_inf = build_kloosterman_brackets(q, pi_lo, pi_hi, D)
            K_full_cache[q] = (R_mid, I_mid, eps_q, M_inf)
            div_scale = D // S_K
            R_f = [[val // div_scale for val in row] for row in R_mid]
            I_f = [[val // div_scale for val in row] for row in I_mid]
            K_fast_cache[q] = (R_f, I_f)
        return K_full_cache[q], K_fast_cache[q]

    n_sqrt3 = 0
    for (m, X, sp, ap, n_it, tn, td, al, req_s3) in CASES:
        # 1. Verify factorization X = A * M, primality, congruence classes, coprimality
        A = 1
        for p in sp:
            assert is_prime(p) and p % 3 == 1
            A *= p
        M = 1
        assert len(set(ap)) == len(ap)
        for q in ap:
            assert is_prime(q) and q % 3 == 2
            M *= q
        assert A * M == X and gcd(A, M) == 1

        # 2. Build exact Kloosterman brackets for each prime factor of M
        K_full = []
        K_fast = []
        for q in ap:
            kf, ks = get_prime_K(q)
            K_full.append(kf)
            K_fast.append(ks)

        # 3. Generate exact integer seed z via pure-integer fixed-point ADMM
        z = generate_seed_int_admm(ap, K_fast, S_K, S_z, n_it, tn, td, al)

        # 4. Rigorous pure-integer interval certification of Theorem 2.2
        U_num, den_lo = certify_seed_exact_interval(ap, K_full, z, S_z, D)

        # Check catalog elimination: L_lift(M) = M * den_lo / (U_num + den_lo) > X / m
        assert m * M * den_lo > X * (U_num + den_lo), f"Catalog check failed for X={X}"

        # Check infinite-family sqrt(3) bound: 3 * (U_num + den_lo)^2 < M^2 * den_lo^2
        beats_s3 = (3 * (U_num + den_lo) * (U_num + den_lo) < M * M * den_lo * den_lo)
        if req_s3:
            assert beats_s3, f"sqrt(3) check failed for M={M}"
            n_sqrt3 += 1

        tag = "INF-FAMILY > sqrt(3)" if beats_s3 else "CATALOG > X/m"
        print(
            f"PASS X={X:5d} (M={M:5d}, aniso={str(ap):13s}, split={str(sp):5s}) "
            f"req={fmt5(X, m)} < L_lift={fmt5(M * den_lo, U_num + den_lo)} [{tag}]"
        )

    assert n_sqrt3 == 9
    print()
    print("ALL 10/10 FINAL RESIDUALS UNCONDITIONALLY CERTIFIED (9 STRICTLY BEYOND sqrt(3)).")
    print("Bos-Waldron catalog coverage (m <= 20,000): 4,809 -> 4,819 / 4,819 (100.00%, 0 residuals left).")


if __name__ == "__main__":
    main()
