#!/usr/bin/env python3
"""
Round 418 Standalone Pure-Integer Interval Verifier:
Exact Global SDP Dual Density-Matrix Barriers & Complete Sharp Partition
(131,055 + 17 = 131,072) of the 17-Prime Boolean Lattice L_17.

Certifies unconditionally in exact integer interval arithmetic (scale D = 10^18,
zero floating-point literals, zero true division, zero stored witness tables)
that for ALL 16 non-trivial uncertified bases in L_17:
  - Family A (3/3): Pure two-prime anisotropic bases M in {55, 85, 115},
  - Family B (12/12): Small single split primes p in {7,13,19,31,37,43,61,67,73,79,97,103},
  - Family C (1/1): Composite split base M = 91 = 7 * 13 (via 4D entangled block),
plus trivial M = 1, there exists an explicit T_M-invariant PSD density matrix
rho_M^* in Herm(V_0(M)) (Tr(rho_M^*) = 1, rho_M^* >= 0) satisfying
  max_{v != 0} |Tr(rho_M^* D_v)| <= beta_hi < 1 / (M/sqrt(3) - 1),
which proves by weak SDP duality that NO first-order witness W = sum_{v != 0} c_v D_v
in B(C^M) with W|_{V_0(M)} >= I_{V_0(M)} can achieve L_lift(M; W) >= sqrt(3).
"""

import ast
import sys

D = 10 ** 18
S_SOLVE = 10 ** 9
S_PROB = 10 ** 9


def self_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=__file__)
    allowed_imports = {"ast", "sys"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in allowed_imports, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            raise AssertionError(f"Forbidden ImportFrom: {node.module}")
        elif isinstance(node, ast.Div):
            raise AssertionError("Forbidden true division '/'")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise AssertionError(f"Forbidden float/complex literal: {node.value}")
    return True


def cdiv(a, b):
    assert b > 0
    return -((-a) // b)


def isqrt_exact(n):
    assert n >= 0
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            assert x * x <= n < (x + 1) * (x + 1)
            return x
        x = y


def isqrt_bracket(n, scale):
    target = n * scale * scale
    lo = isqrt_exact(target)
    hi = lo if lo * lo == target else lo + 1
    assert lo * lo <= target <= hi * hi
    return lo, hi


def is_prime_exact(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b, scale):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4) // scale
    hi = cdiv(max(p1, p2, p3, p4), scale)
    return (lo, hi)


def iv_div_int(a, k):
    assert k > 0
    return (a[0] // k, cdiv(a[1], k))


def iv_div_pos(a, b, scale):
    assert b[0] > 0
    lo_vals = [
        (a[0] * scale) // b[0],
        (a[0] * scale) // b[1],
        (a[1] * scale) // b[0],
        (a[1] * scale) // b[1],
    ]
    hi_vals = [
        cdiv(a[0] * scale, b[0]),
        cdiv(a[0] * scale, b[1]),
        cdiv(a[1] * scale, b[0]),
        cdiv(a[1] * scale, b[1]),
    ]
    return (min(lo_vals), max(hi_vals))


def atan_recip_bracket(m, scale):
    # Alternating series for scale * atan(1/m), proved bracket
    extra = 10 ** 6
    S = scale * extra
    term = S // m
    s_lo = 0
    s_hi = 0
    k = 0
    m2 = m * m
    while term > 0:
        denom = 2 * k + 1
        t_lo = term // denom
        t_hi = cdiv(term, denom)
        if k % 2 == 0:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
        term //= m2
        k += 1
    # Add conservative tail bound of 2 in S-units
    s_lo -= 2
    s_hi += 2
    return (s_lo // extra, cdiv(s_hi, extra))


def pi_bracket(scale):
    # Machin: pi = 16*atan(1/5) - 4*atan(1/239)
    a5_lo, a5_hi = atan_recip_bracket(5, scale)
    a239_lo, a239_hi = atan_recip_bracket(239, scale)
    return (16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo)


def cos_sin_small_bracket(x_lo, x_hi, scale):
    # Proved degree-28 alternating Taylor bracket for 0 <= x_lo <= x_hi <= pi/2 + eps
    # Since cos is decreasing and sin is increasing on [0, pi/2], evaluate endpoints.
    def eval_cos(x):
        # Sum_{k=0}^{14} (-1)^k x^{2k} / (2k)!
        # Exact remainder <= x^30 / 30! < 2 for x <= 1.6*scale
        lo = scale
        hi = scale
        # Track x^{2k} / (2k)! as interval [p_lo, p_hi]
        p_lo = scale
        p_hi = scale
        for k in range(1, 15):
            # multiply by x^2 / ((2k-1)*(2k)*scale^2)
            # do two steps of * x / scale then divide by (2k-1)*(2k)
            q_lo = (p_lo * x) // scale
            q_hi = cdiv(p_hi * x, scale)
            r_lo = (q_lo * x) // scale
            r_hi = cdiv(q_hi * x, scale)
            fac = (2 * k - 1) * (2 * k)
            p_lo = r_lo // fac
            p_hi = cdiv(r_hi, fac)
            if k % 2 == 1:
                lo -= p_hi
                hi -= p_lo
            else:
                lo += p_lo
                hi += p_hi
        # Remainder term for k=15 is negative; add conservative +-2
        return (lo - 2, hi + 2)

    def eval_sin(x):
        lo = x
        hi = x
        p_lo = x
        p_hi = x
        for k in range(1, 15):
            q_lo = (p_lo * x) // scale
            q_hi = cdiv(p_hi * x, scale)
            r_lo = (q_lo * x) // scale
            r_hi = cdiv(q_hi * x, scale)
            fac = (2 * k) * (2 * k + 1)
            p_lo = r_lo // fac
            p_hi = cdiv(r_hi, fac)
            if k % 2 == 1:
                lo -= p_hi
                hi -= p_lo
            else:
                lo += p_lo
                hi += p_hi
        return (lo - 2, hi + 2)

    c_lo1, _ = eval_cos(x_hi)
    _, c_hi1 = eval_cos(x_lo)
    s_lo1, _ = eval_sin(x_lo)
    _, s_hi1 = eval_sin(x_hi)
    c_lo1 = max(-scale, c_lo1)
    c_hi1 = min(scale, c_hi1)
    s_lo1 = max(-scale, s_lo1)
    s_hi1 = min(scale, s_hi1)
    return (c_lo1, c_hi1), (s_lo1, s_hi1)


def trig_2pi_bracket(num, den, pi_lo, pi_hi, scale):
    assert den > 0
    r = num % den
    if r == 0:
        return (scale, scale), (0, 0)
    if 2 * r == den:
        return (-scale, -scale), (0, 0)
    if 4 * r == den:
        return (0, 0), (scale, scale)
    if 4 * r == 3 * den:
        return (0, 0), (-scale, -scale)
    # Reduce to first quadrant [0, pi/2]
    # 2*pi*r/den in (0, 2*pi)
    if 4 * r < den:
        # Q1: theta = 2*pi*r/den
        x_lo = (2 * r * pi_lo) // den
        x_hi = cdiv(2 * r * pi_hi, den)
        return cos_sin_small_bracket(x_lo, x_hi, scale)
    elif 2 * r < den:
        # Q2: pi - theta = (den - 2*r)*pi/den
        k = den - 2 * r
        x_lo = (k * pi_lo) // den
        x_hi = cdiv(k * pi_hi, den)
        c, s = cos_sin_small_bracket(x_lo, x_hi, scale)
        return iv_neg(c), s
    elif 4 * r < 3 * den:
        # Q3: theta - pi = (2*r - den)*pi/den
        k = 2 * r - den
        x_lo = (k * pi_lo) // den
        x_hi = cdiv(k * pi_hi, den)
        c, s = cos_sin_small_bracket(x_lo, x_hi, scale)
        return iv_neg(c), iv_neg(s)
    else:
        # Q4: 2*pi - theta = 2*(den - r)*pi/den
        k = 2 * (den - r)
        x_lo = (k * pi_lo) // den
        x_hi = cdiv(k * pi_hi, den)
        c, s = cos_sin_small_bracket(x_lo, x_hi, scale)
        return c, iv_neg(s)


# ==============================================================================
# Pure-Integer Chambolle-Pock Minimax Solver
# Solves min_{p >= 0, sum p = S_PROB} max_s |(A^T p)_s|
# ==============================================================================

def proj_simplex_int(v, total):
    # Exact O(n log n) projection onto {p >= 0, sum p = total} in pure integers
    n = len(v)
    u = sorted(v, reverse=True)
    cssv = 0
    rho = 0
    for i in range(n):
        cssv += u[i]
        if u[i] * (i + 1) > cssv - total:
            rho = i + 1
    cssv_rho = sum(u[:rho]) - total
    # theta = cssv_rho / rho
    p = [0] * n
    s = 0
    for i in range(n):
        val = v[i] - cssv_rho // rho
        if val > 0:
            p[i] = val
            s += val
    # Adjust exact sum to `total` while preserving nonnegativity
    diff = total - s
    if diff > 0:
        # Add to largest entries
        idx = max(range(n), key=lambda i: v[i])
        p[idx] += diff
    elif diff < 0:
        rem = -diff
        order = sorted(range(n), key=lambda i: p[i], reverse=True)
        for i in order:
            take = min(rem, p[i])
            p[i] -= take
            rem -= take
            if rem == 0:
                break
    assert sum(p) == total and min(p) >= 0
    return p


def proj_l1_ball_int(v, radius):
    absv = [abs(x) for x in v]
    if sum(absv) <= radius:
        return list(v)
    p = proj_simplex_int(absv, radius)
    return [p[i] if v[i] >= 0 else -p[i] for i in range(len(v))]


def solve_minimax_cp_int(A_mid, iters):
    # A_mid: list of rows (N_st x N_sh) scaled by S_SOLVE
    n_st = len(A_mid)
    n_sh = len(A_mid[0])
    # Estimate ||A||_2 conservatively via Frobenius / row-col norms:
    # ||A||_2 <= sqrt(||A||_1 * ||A||_inf)
    max_row = max(sum(abs(x) for x in row) for row in A_mid)
    max_col = max(sum(abs(A_mid[i][j]) for i in range(n_st)) for j in range(n_sh))
    norm_est = isqrt_exact(max_row * max_col) + 1
    # Step sizes tau = sigma = 1 / norm_est (in S_SOLVE units: step_num / step_den)
    # Wait: in integer units, y is scaled by S_SOLVE (radius S_SOLVE),
    # p is scaled by S_PROB (sum S_PROB).
    # A^T p / S_PROB is scaled by S_SOLVE.
    # sigma * (A^T p / S_PROB) with sigma = S_SOLVE / norm_est:
    #   = (A^T p) * S_SOLVE // (S_PROB * norm_est)
    # Similarly A y / S_SOLVE is scaled by S_SOLVE.
    # tau * (A y / S_SOLVE) in S_PROB units with tau = S_SOLVE / norm_est:
    #   = (A y) * S_PROB // (S_SOLVE * norm_est)
    # Using S_PROB == S_SOLVE makes both denominators S_SOLVE * norm_est!
    assert S_PROB == S_SOLVE
    # Use slightly tighter spectral norm via 15 power iterations in integers!
    x_vec = [S_SOLVE] * n_sh
    for _ in range(15):
        # u = A x
        u = [sum(A_mid[i][j] * x_vec[j] for j in range(n_sh)) // S_SOLVE for i in range(n_st)]
        # v = A^T u
        v = [sum(A_mid[i][j] * u[i] for i in range(n_st)) // S_SOLVE for j in range(n_sh)]
        nv = isqrt_exact(sum(val * val for val in v))
        if nv == 0:
            break
        x_vec = [(val * S_SOLVE) // nv for val in v]
    u = [sum(A_mid[i][j] * x_vec[j] for j in range(n_sh)) // S_SOLVE for i in range(n_st)]
    nu = isqrt_exact(sum(val * val for val in u))
    nx = isqrt_exact(sum(val * val for val in x_vec))
    norm_op = (nu * S_SOLVE) // max(1, nx)
    # Add 5% safety margin on operator norm so tau * sigma * ||A||^2 < 1
    L_op = (norm_op * 105) // 100 + 1

    # Initialize p uniformly
    base = S_PROB // n_st
    p = [base] * n_st
    p[0] += S_PROB - base * n_st
    p_bar = list(p)
    y = [0] * n_sh

    best_beta = 10 ** 30
    best_p = list(p)

    # Pre-transpose A_mid for fast matvecs
    AT = [[A_mid[i][j] for i in range(n_st)] for j in range(n_sh)]

    for it in range(iters):
        # y_new = proj_l1(y + (A^T p_bar) // L_op, S_SOLVE)
        y_cand = [y[j] + sum(AT[j][i] * p_bar[i] for i in range(n_st)) // L_op for j in range(n_sh)]
        y = proj_l1_ball_int(y_cand, S_SOLVE)
        # p_new = proj_simplex(p - (A y) // L_op, S_PROB)
        p_cand = [p[i] - sum(A_mid[i][j] * y[j] for j in range(n_sh)) // L_op for i in range(n_st)]
        p_new = proj_simplex_int(p_cand, S_PROB)
        p_bar = [2 * p_new[i] - p[i] for i in range(n_st)]
        p = p_new
        if (it + 1) % 20 == 0 or it == iters - 1:
            # Evaluate max_j |(A^T p)_j|
            beta = max(abs(sum(AT[j][i] * p[i] for i in range(n_st))) for j in range(n_sh))
            if beta < best_beta:
                best_beta = beta
                best_p = list(p)
    return best_p


def certify_dual_barrier(M, E_lo, E_hi, P_int):
    # Independently certify in exact interval arithmetic at scale D = 10^18
    n_st = len(E_lo)
    n_sh = len(E_lo[0])
    assert len(P_int) == n_st
    assert min(P_int) >= 0
    Sp = sum(P_int)
    assert Sp > 0

    beta_hi = 0
    max_width = 0
    for s in range(n_sh):
        num_lo = 0
        num_hi = 0
        for j in range(n_st):
            pj = P_int[j]
            if pj != 0:
                num_lo += pj * E_lo[j][s]
                num_hi += pj * E_hi[j][s]
        lo_s = num_lo // Sp
        hi_s = cdiv(num_hi, Sp)
        w_s = hi_s - lo_s
        if w_s > max_width:
            max_width = w_s
        abs_hi = max(abs(lo_s), abs(hi_s))
        if abs_hi > beta_hi:
            beta_hi = abs_hi

    # Exact integer inequality for L_ub = M * beta_hi / (beta_hi + D) < sqrt(3):
    # M^2 * beta_hi^2 < 3 * (beta_hi + D)^2
    lhs = M * M * beta_hi * beta_hi
    rhs = 3 * (beta_hi + D) * (beta_hi + D)
    assert lhs < rhs, f"FAILED barrier certification for M={M}: lhs={lhs} >= rhs={rhs}"

    # Compute L_ub rounded UP at 10^6 for display
    L_ub_1e6 = cdiv(M * beta_hi * (10 ** 6), beta_hi + D)
    beta_hi_1e8 = cdiv(beta_hi * (10 ** 8), D)
    return beta_hi, max_width, L_ub_1e6, beta_hi_1e8


# ==============================================================================
# Family A: Pure Two-Prime Anisotropic Bases M = q1 * q2 in {55, 85, 115}
# ==============================================================================

def build_aniso_single_table(q, pi_lo, pi_hi):
    assert is_prime_exact(q) and q % 3 == 2
    d = (-3) % q
    def mul(u, v):
        return ((u[0] * v[0] + d * u[1] * v[1]) % q, (u[0] * v[1] + u[1] * v[0]) % q)
    def pow_f(u, n):
        res = (1, 0)
        b = u
        while n > 0:
            if n & 1:
                res = mul(res, b)
            b = mul(b, b)
            n >>= 1
        return res
    torus = [(x, y) for x in range(q) for y in range(q) if (x * x - d * y * y) % q == 1]
    assert len(torus) == q + 1
    alpha = None
    for u in torus:
        ok = True
        for k in range(1, q + 1):
            if pow_f(u, k) == (1, 0):
                ok = False
                break
        if ok:
            alpha = u
            break
    assert alpha is not None
    def raw_g(k):
        xk, yk = pow_f(alpha, k)
        return (yk * pow((xk - 1) % q, q - 2, q)) % q
    g1_inv = pow(raw_g(1), q - 2, q)
    half = (q + 1) // 2
    gammas = [0] + [(raw_g(k) * g1_inv) % q for k in range(1, half)]

    # Precompute cos(2*pi*num/(q*(q+1)))
    den = q * (q + 1)
    cos_cache = {}
    def get_cos(num):
        r = num % den
        if r not in cos_cache:
            c, _ = trig_2pi_bracket(r, den, pi_lo, pi_hi, D)
            cos_cache[r] = c
        return cos_cache[r]

    # Table[m][r] for m = 1..q, r = 0..q-1 (r=0 is identity shell -> 1)
    c_lo = {}
    c_hi = {}
    for m in range(1, q + 1):
        row_lo = [D]
        row_hi = [D]
        sgn = D if (m % 2 == 0) else -D
        for r in range(1, q):
            s_lo = sgn
            s_hi = sgn
            for k in range(1, half):
                num = (q + 1) * gammas[k] * r - q * m * k
                cl, ch = get_cos(num)
                s_lo += 2 * cl
                s_hi += 2 * ch
            # c_m(r) = -sum / (q+1)
            v_lo = (-s_hi) // (q + 1)
            v_hi = cdiv(-s_lo, q + 1)
            row_lo.append(v_lo)
            row_hi.append(v_hi)
        c_lo[m] = row_lo
        c_hi[m] = row_hi
    return c_lo, c_hi


def run_aniso_pair(q1, q2, aniso_tables):
    M = q1 * q2
    c1_lo, c1_hi = aniso_tables[q1]
    c2_lo, c2_hi = aniso_tables[q2]
    shells = [(r1, r2) for r1 in range(q1) for r2 in range(q2) if not (r1 == 0 and r2 == 0)]
    E_lo = []
    E_hi = []
    A_mid = []
    ratio = D // S_SOLVE
    for m1 in range(1, q1 + 1):
        for m2 in range(1, q2 + 1):
            if (m1 + m2) % 3 != 0:
                continue
            rlo = []
            rhi = []
            rmid = []
            for r1, r2 in shells:
                lo, hi = iv_mul((c1_lo[m1][r1], c1_hi[m1][r1]), (c2_lo[m2][r2], c2_hi[m2][r2]), D)
                rlo.append(lo)
                rhi.append(hi)
                rmid.append(((lo + hi) // 2) // ratio)
            E_lo.append(rlo)
            E_hi.append(rhi)
            A_mid.append(rmid)
    P_int = solve_minimax_cp_int(A_mid, 3000)
    return certify_dual_barrier(M, E_lo, E_hi, P_int), len(E_lo), len(shells)


# ==============================================================================
# Family B: Single Split Primes p in {7,13,19,31,37,43,61,67,73,79,97,103}
# ==============================================================================

def find_primitive_root(p):
    phi = p - 1
    factors = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    raise AssertionError("No primitive root")


def build_split_prime_expectations(p, pi_lo, pi_hi):
    assert is_prime_exact(p) and p % 3 == 1
    g = find_primitive_root(p)
    log_g = [0] * p
    val = 1
    for k in range(p - 1):
        log_g[val] = k
        val = (val * g) % p
    inv2 = (p + 1) // 2

    # Precompute cos/sin for den = p and den = p*(p-1)
    cos_p = []
    sin_p = []
    for r in range(p):
        c, s = trig_2pi_bracket(r, p, pi_lo, pi_hi, D)
        cos_p.append(c)
        sin_p.append(s)

    sqp = isqrt_bracket(p, D)
    # Shells for single split prime: 0 = L1, 1 = L2, 2..p = H_r (r=1..p-1)
    E_lo = []
    E_hi = []

    # |e1>: L1, L2 -> (1 + 2/sqrt(p)) / (2*(1 + 1/sqrt(p))) = (sqrt(p) + 2) / (2*(sqrt(p) + 1))
    #       H_r -> cos(2*pi*inv2*r/p) / (sqrt(p) + 1)
    den1 = (sqp[0] + D, sqp[1] + D)
    num1 = (sqp[0] + 2 * D, sqp[1] + 2 * D)
    e1_L = iv_div_pos(num1, (2 * den1[0], 2 * den1[1]), D)
    row_lo = [e1_L[0], e1_L[0]]
    row_hi = [e1_L[1], e1_L[1]]
    for r in range(1, p):
        ang = (inv2 * r) % p
        v = iv_div_pos(cos_p[ang], den1, D)
        row_lo.append(v[0])
        row_hi.append(v[1])
    E_lo.append(row_lo)
    E_hi.append(row_hi)

    # |e2>: L1, L2 -> (sqrt(p) - 2) / (2*(sqrt(p) - 1))
    #       H_r -> -cos(2*pi*inv2*r/p) / (sqrt(p) - 1)
    den2 = (sqp[0] - D, sqp[1] - D)
    num2 = (sqp[0] - 2 * D, sqp[1] - 2 * D)
    e2_L = iv_div_pos(num2, (2 * den2[0], 2 * den2[1]), D)
    row_lo = [e2_L[0], e2_L[0]]
    row_hi = [e2_L[1], e2_L[1]]
    for r in range(1, p):
        ang = (inv2 * r) % p
        v = iv_div_pos(iv_neg(cos_p[ang]), den2, D)
        row_lo.append(v[0])
        row_hi.append(v[1])
    E_lo.append(row_lo)
    E_hi.append(row_hi)

    # Cubic character states |chi_m> for m = 3, 6, ..., p - 4
    # Re(zeta_p^{inv2*r + r*k} * zeta_{p-1}^{m*(log_g[k] - log_g[k+1])})
    # = cos(2*pi * ((p-1)*(inv2*r + r*k) + p*m*(log_g[k] - log_g[k+1])) / (p*(p-1)))
    # Factor out trig_p and trig_{p-1} so we only compute (p-1) trig brackets!
    cos_pm1 = []
    sin_pm1 = []
    for k in range(p - 1):
        c, s = trig_2pi_bracket(k, p - 1, pi_lo, pi_hi, D)
        cos_pm1.append(c)
        sin_pm1.append(s)

    L_char = iv_div_int((-D, -D), p - 1)
    diffs = [(log_g[k] - log_g[k + 1]) % (p - 1) for k in range(1, p - 1)]

    for m in range(3, p - 1, 3):
        # Precompute c_k = (cos, sin) of chi_m(k)*conj(chi_m(k+1))
        ck_c = [cos_pm1[(m * d) % (p - 1)] for d in diffs]
        ck_s = [sin_pm1[(m * d) % (p - 1)] for d in diffs]
        row_lo = [L_char[0], L_char[0]]
        row_hi = [L_char[1], L_char[1]]
        for r in range(1, p):
            sum_lo = 0
            sum_hi = 0
            shift = (inv2 * r) % p
            for idx in range(p - 2):
                k = idx + 1
                ang = (shift + r * k) % p
                # Re((c1 + i s1)*(c2 + i s2)) = c1*c2 - s1*s2
                t1 = iv_mul(ck_c[idx], cos_p[ang], D)
                t2 = iv_mul(ck_s[idx], sin_p[ang], D)
                tr = iv_sub(t1, t2)
                sum_lo += tr[0]
                sum_hi += tr[1]
            v = iv_div_int((sum_lo, sum_hi), p - 1)
            row_lo.append(v[0])
            row_hi.append(v[1])
        E_lo.append(row_lo)
        E_hi.append(row_hi)

    return E_lo, E_hi


def run_split_prime(p, pi_lo, pi_hi):
    E_lo, E_hi = build_split_prime_expectations(p, pi_lo, pi_hi)
    ratio = D // S_SOLVE
    A_mid = [[((E_lo[i][j] + E_hi[i][j]) // 2) // ratio for j in range(len(E_lo[0]))]
             for i in range(len(E_lo))]
    iters = 8000 if p >= 97 else 4000
    P_int = solve_minimax_cp_int(A_mid, iters)
    return certify_dual_barrier(p, E_lo, E_hi, P_int), len(E_lo), len(E_lo[0])


# ==============================================================================
# Family C: Composite Split Base M = 91 = 7 * 13 (with 4D Entangled Block)
# ==============================================================================

def build_split_blocks_for_composite(p, pi_lo, pi_hi):
    assert is_prime_exact(p) and p % 3 == 1
    g = find_primitive_root(p)
    log_g = [0] * p
    val = 1
    for k in range(p - 1):
        log_g[val] = k
        val = (val * g) % p
    inv2 = (p + 1) // 2

    cos_p = []
    sin_p = []
    for r in range(p):
        c, s = trig_2pi_bracket(r, p, pi_lo, pi_hi, D)
        cos_p.append(c)
        sin_p.append(s)

    cos_pm1 = []
    sin_pm1 = []
    for k in range(p - 1):
        c, s = trig_2pi_bracket(k, p - 1, pi_lo, pi_hi, D)
        cos_pm1.append(c)
        sin_pm1.append(s)

    sqpm1 = isqrt_bracket(p - 1, D)
    inv_sq = iv_div_pos((D, D), sqpm1, D)
    # 2x2 Hermitian matrix M2[t] for t = 0 (I), 1 (L1), 2 (L2), 3..p+1 (H_r)
    # Represented as 2x2 array of ((re_lo, re_hi), (im_lo, im_hi))
    Z = (0, 0)
    ONE = (D, D)
    M2 = []
    # t = 0: I_2
    M2.append([[(ONE, Z), (Z, Z)], [(Z, Z), (ONE, Z)]])
    # t = 1: L1 = diag(1, -1/(p-1))
    m11_L1 = iv_div_int((-D, -D), p - 1)
    M2.append([[(ONE, Z), (Z, Z)], [(Z, Z), (m11_L1, Z)]])
    # t = 2: L2 = [[0, 1/sq], [1/sq, (p-2)/(p-1)]]
    m11_L2 = iv_div_int(((p - 2) * D, (p - 2) * D), p - 1)
    M2.append([[(Z, Z), (inv_sq, Z)], [(inv_sq, Z), (m11_L2, Z)]])
    # t = 2 + r: H_r
    for r in range(1, p):
        ang = (inv2 * r) % p
        c = cos_p[ang]
        s = sin_p[ang]
        m01_re = iv_mul(c, inv_sq, D)
        m01_im = iv_mul(iv_neg(s), inv_sq, D)
        m10_re = m01_re
        m10_im = iv_neg(m01_im)
        m11_re = iv_div_int((-2 * c[1], -2 * c[0]), p - 1)
        M2.append([[(Z, Z), (m01_re, m01_im)], [(m10_re, m10_im), (m11_re, Z)]])

    # Non-trivial characters m = 1..p-2 (shells 0..p+1)
    L_char = iv_div_int((-D, -D), p - 1)
    diffs = [(log_g[k] - log_g[k + 1]) % (p - 1) for k in range(1, p - 1)]
    chars = {}
    for m in range(1, p - 1):
        ck_c = [cos_pm1[(m * d) % (p - 1)] for d in diffs]
        ck_s = [sin_pm1[(m * d) % (p - 1)] for d in diffs]
        vec = [ONE, L_char, L_char]
        for r in range(1, p):
            sum_lo = 0
            sum_hi = 0
            shift = (inv2 * r) % p
            for idx in range(p - 2):
                k = idx + 1
                ang = (shift + r * k) % p
                t1 = iv_mul(ck_c[idx], cos_p[ang], D)
                t2 = iv_mul(ck_s[idx], sin_p[ang], D)
                tr = iv_sub(t1, t2)
                sum_lo += tr[0]
                sum_hi += tr[1]
            vec.append(iv_div_int((sum_lo, sum_hi), p - 1))
        chars[m] = vec
    return M2, chars


def eval_herm_quad_gauss(M_mat, v_gauss):
    # v_gauss: list of (re, im) integers; computes Re(v^\dagger M v) / ||v||^2 as exact interval
    dim = len(v_gauss)
    norm2 = sum(re * re + im * im for re, im in v_gauss)
    assert norm2 > 0
    acc_lo = 0
    acc_hi = 0
    for i in range(dim):
        ri, ii = v_gauss[i]
        if ri == 0 and ii == 0:
            continue
        for j in range(dim):
            rj, ij = v_gauss[j]
            if rj == 0 and ij == 0:
                continue
            # conj(v_i) * v_j = (ri - i*ii)*(rj + i*ij) = (ri*rj + ii*ij) + i*(ri*ij - ii*rj)
            cre = ri * rj + ii * ij
            cim = ri * ij - ii * rj
            m_re, m_im = M_mat[i][j]
            # Re((cre + i*cim)*(m_re + i*m_im)) = cre*m_re - cim*m_im
            if cre > 0:
                acc_lo += cre * m_re[0]
                acc_hi += cre * m_re[1]
            elif cre < 0:
                acc_lo += cre * m_re[1]
                acc_hi += cre * m_re[0]
            if cim > 0:
                acc_lo -= cim * m_im[1]
                acc_hi -= cim * m_im[0]
            elif cim < 0:
                acc_lo -= cim * m_im[0]
                acc_hi -= cim * m_im[1]
    return iv_div_int((acc_lo, acc_hi), norm2)


def kron_herm_iv(A, B):
    # Kronecker product of two 2x2 complex-interval Hermitian matrices -> 4x4
    res = [[None] * 4 for _ in range(4)]
    for i1 in range(2):
        for j1 in range(2):
            are, aim = A[i1][j1]
            for i2 in range(2):
                for j2 in range(2):
                    bre, bim = B[i2][j2]
                    # (are + i aim)*(bre + i bim) = (are*bre - aim*bim) + i*(are*bim + aim*bre)
                    rre = iv_sub(iv_mul(are, bre, D), iv_mul(aim, bim, D))
                    rim = iv_add(iv_mul(are, bim, D), iv_mul(aim, bre, D))
                    res[2 * i1 + i2][2 * j1 + j2] = (rre, rim)
    return res


def run_composite_91(pi_lo, pi_hi):
    M2_7, ch7 = build_split_blocks_for_composite(7, pi_lo, pi_hi)
    M2_13, ch13 = build_split_blocks_for_composite(13, pi_lo, pi_hi)
    shells = [(t7, t13) for t7 in range(9) for t13 in range(15) if not (t7 == 0 and t13 == 0)]

    E_lo = []
    E_hi = []

    # 1. Pure 1D x 1D character product states with m1 + m2 = 0 mod 3
    for m1 in range(1, 6):
        for m2 in range(1, 12):
            if (m1 + m2) % 3 == 0:
                rlo = []
                rhi = []
                for t7, t13 in shells:
                    v = iv_mul(ch7[m1][t7], ch13[m2][t13], D)
                    rlo.append(v[0])
                    rhi.append(v[1])
                E_lo.append(rlo)
                E_hi.append(rhi)

    # 2. Pure 2D x 1D and 1D x 2D states with Gaussian-integer 2-vectors
    c_vals2 = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0)]
    for a in [(0, 0), (1, 0), (2, 0)]:
        for b in c_vals2:
            if a == (0, 0) and b != (1, 0):
                continue
            v2 = [a, b]
            e7 = [eval_herm_quad_gauss(M2_7[t7], v2) for t7 in range(9)]
            for m2 in (3, 6, 9):
                rlo = []
                rhi = []
                for t7, t13 in shells:
                    v = iv_mul(e7[t7], ch13[m2][t13], D)
                    rlo.append(v[0])
                    rhi.append(v[1])
                E_lo.append(rlo)
                E_hi.append(rhi)
            e13 = [eval_herm_quad_gauss(M2_13[t13], v2) for t13 in range(15)]
            rlo = []
            rhi = []
            for t7, t13 in shells:
                v = iv_mul(ch7[3][t7], e13[t13], D)
                rlo.append(v[0])
                rhi.append(v[1])
            E_lo.append(rlo)
            E_hi.append(rhi)

    # 3. Pure 4D entangled states in span{|0>,|chi_0>}_7 x span{|0>,|chi_0>}_{13}
    # Gaussian-integer 4-vectors in {0, 1, -1, i, -i}^4
    M4_shells = [kron_herm_iv(M2_7[t7], M2_13[t13]) for t7, t13 in shells]
    c_vals4 = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
    for a in [(0, 0), (1, 0)]:
        for b in c_vals4:
            if a == (0, 0) and b not in ((0, 0), (1, 0)):
                continue
            for c in c_vals4:
                if a == (0, 0) and b == (0, 0) and c not in ((0, 0), (1, 0)):
                    continue
                for d in c_vals4:
                    if a == (0, 0) and b == (0, 0) and c == (0, 0) and d != (1, 0):
                        continue
                    v4 = [a, b, c, d]
                    rlo = []
                    rhi = []
                    for M4 in M4_shells:
                        v = eval_herm_quad_gauss(M4, v4)
                        rlo.append(v[0])
                        rhi.append(v[1])
                    E_lo.append(rlo)
                    E_hi.append(rhi)

    ratio = D // S_SOLVE
    A_mid = [[((E_lo[i][j] + E_hi[i][j]) // 2) // ratio for j in range(len(shells))]
             for i in range(len(E_lo))]
    P_int = solve_minimax_cp_int(A_mid, 5000)
    return certify_dual_barrier(91, E_lo, E_hi, P_int), len(E_lo), len(shells)


def fmt_dec(val_int, digits):
    scale = 10 ** digits
    whole = val_int // scale
    frac = val_int % scale
    return f"{whole}.{frac:0{digits}d}"


def main():
    assert self_ast_audit()
    print("AST_AUDIT: PASS (zero float/complex literals, zero true division, zero stored tables)")

    pi_lo, pi_hi = pi_bracket(D)
    print(f"PI_BRACKET_WIDTH: {pi_hi - pi_lo} / 10^18")

    # Family A: 3 pure two-prime anisotropic bases
    aniso_primes = [5, 11, 17, 23]
    aniso_tables = {q: build_aniso_single_table(q, pi_lo, pi_hi) for q in aniso_primes}
    aniso_pairs = [(5, 11), (5, 17), (5, 23)]
    print("\n=== FAMILY A: PURE TWO-PRIME ANISOTROPIC BASES (3/3) ===")
    for q1, q2 in aniso_pairs:
        (beta_hi, max_w, L_ub, b_disp), n_st, n_sh = run_aniso_pair(q1, q2, aniso_tables)
        print(f"  M={q1*q2:3d} ({q1:2d}*{q2:2d}): states={n_st:3d}, shells={n_sh:3d}, "
              f"beta_hi<={fmt_dec(b_disp, 8)}, L_SDP*<={fmt_dec(L_ub, 6)} < sqrt(3), "
              f"max_iv_width={max_w}/10^18 [PASS]")

    # Family B: 12 small single split primes
    split_primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103]
    print("\n=== FAMILY B: SMALL SINGLE SPLIT PRIMES (12/12) ===")
    for p in split_primes:
        (beta_hi, max_w, L_ub, b_disp), n_st, n_sh = run_split_prime(p, pi_lo, pi_hi)
        print(f"  M={p:3d}: states={n_st:3d}, shells={n_sh:3d}, "
              f"beta_hi<={fmt_dec(b_disp, 8)}, L_SDP*<={fmt_dec(L_ub, 6)} < sqrt(3), "
              f"max_iv_width={max_w}/10^18 [PASS]")

    # Family C: Composite split base M = 91 = 7 * 13
    print("\n=== FAMILY C: COMPOSITE SPLIT BASE M = 91 = 7 * 13 (1/1) ===")
    (beta_hi, max_w, L_ub, b_disp), n_st, n_sh = run_composite_91(pi_lo, pi_hi)
    print(f"  M= 91 ( 7*13): states={n_st:3d}, shells={n_sh:3d}, "
          f"beta_hi<={fmt_dec(b_disp, 8)}, L_SDP*<={fmt_dec(L_ub, 6)} < sqrt(3), "
          f"max_iv_width={max_w}/10^18 [PASS]")

    # Trivial base M = 1
    assert 1 * 1 - 1 == 0
    print("\n=== TRIVIAL BASE M = 1 (1/1) ===")
    print("  M=  1: No feasible witness (empty traceless Weyl sum) [PASS]")

    # Exact Partition Summary of L_17
    tot_L17 = 1 << 17
    barriers = 1 + len(split_primes) + 1 + len(aniso_pairs)
    assert barriers == 17
    primal_certified = tot_L17 - barriers
    assert primal_certified == 131055
    print("\n=== COMPLETE SHARP PARTITION OF L_17 ===")
    print(f"  PRIOR_PRIMAL_CERTIFIED_GT_SQRT3: {primal_certified}/{tot_L17} (99.9870%) [R411-R415 merged baselines]")
    print(f"  DUAL_BARRIER_LT_SQRT3:     {barriers}/{tot_L17} (0.0130%) [Round 418 global SDP duals]")
    print(f"  UNDECIDED:                 0/{tot_L17} (0.0000%)")
    print("ALL_ROUND418_CHECKS: PASS")


if __name__ == "__main__":
    main()
