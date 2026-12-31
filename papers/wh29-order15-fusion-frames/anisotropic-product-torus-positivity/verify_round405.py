#!/usr/bin/env python3
"""
Round 405 Pure-Integer Zero-Float Verifier
Exact Rational Product-Torus Dual Positivity Certificates for r = 0 Anisotropic Moduli
X in {55, 145, 445, 745, 895} (all strictly beating L_cert > sqrt(3)).

Self-AST-audited: zero float literals, zero float/math/numpy/decimal/fractions
imports or calls, and zero true-division (/) operators anywhere in this file.
"""

import ast
import sys


def self_ast_audit():
    """Verify this script contains zero floating-point constructs or true division."""
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=__file__)
    banned_modules = {"math", "cmath", "numpy", "scipy", "decimal", "fractions", "random", "mpmath"}
    banned_names = {"float", "complex"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError("Float/complex literal found in verifier")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError("True division (/) operator found in verifier")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    raise AssertionError("Banned module imported: " + alias.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                raise AssertionError("Banned module imported: " + node.module)
        if isinstance(node, ast.Name) and node.id in banned_names:
            raise AssertionError("Banned builtin name referenced: " + node.id)
    return True


def cdiv(a, b):
    """Exact integer ceiling division for b > 0."""
    assert b > 0
    return -((-a) // b)


def iv_add(iv1, iv2):
    return (iv1[0] + iv2[0], iv1[1] + iv2[1])


def iv_neg(iv):
    return (-iv[1], -iv[0])


def iv_scale_int(iv, k):
    if k >= 0:
        return (iv[0] * k, iv[1] * k)
    return (iv[1] * k, iv[0] * k)


def iv_mul_scaled(iv1, iv2, D):
    """Given [a,b] and [c,d] representing reals scaled by D, return [lo,hi] for product scaled by D."""
    a, b = iv1
    c, d = iv2
    prods = (a * c, a * d, b * c, b * d)
    return (min(prods) // D, cdiv(max(prods), D))


def arctan_inv_bracket(q, D, n_terms):
    """
    Rigorous integer bracket [lo, hi] for D * arctan(1/q) where q >= 5,
    using Leibniz alternating series: arctan(1/q) = sum_{k>=0} (-1)^k / ((2k+1) * q^(2k+1)).
    Even partial sum (ending at +term, k even) is an upper bound;
    Odd partial sum (ending at -term, k odd) is a lower bound.
    """
    assert q >= 5 and n_terms >= 2 and n_terms % 2 == 0
    # Compute with extra guard precision G = 10^6
    G = 10**6
    DG = D * G
    lo_sum = 0
    hi_sum = 0
    q_pow = q
    q2 = q * q
    for k in range(n_terms):
        denom = (2 * k + 1) * q_pow
        t_lo = DG // denom
        t_hi = cdiv(DG, denom)
        if k % 2 == 0:
            # +term
            lo_sum += t_lo
            hi_sum += t_hi
        else:
            # -term
            lo_sum -= t_hi
            hi_sum -= t_lo
        q_pow *= q2
    # After even number of terms (last k = n_terms - 1 is odd, negative),
    # the exact value is strictly ABOVE the partial sum and strictly BELOW
    # partial sum + next positive term (k = n_terms).
    next_denom = (2 * n_terms + 1) * q_pow
    next_hi = cdiv(DG, next_denom)
    final_lo = lo_sum // G
    final_hi = cdiv(hi_sum + next_hi, G)
    assert final_lo <= final_hi
    return (final_lo, final_hi)


def prove_pi_bracket(D):
    """Prove [pi_lo, pi_hi] for D * pi via Machin formula: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a5_lo, a5_hi = arctan_inv_bracket(5, D, 40)
    a239_lo, a239_hi = arctan_inv_bracket(239, D, 16)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    # Sanity check against known digits of pi
    assert pi_lo <= pi_hi
    assert pi_hi - pi_lo <= 100
    assert pi_lo // (D // 10**12) == 3141592653589
    return (pi_lo, pi_hi)


def cos_on_quarter_bracket(x_lo, x_hi, D):
    """
    Rigorous integer bracket for D * cos(x) where 0 <= x_lo/D <= x <= x_hi/D <= pi/2.
    Since cos is decreasing on [0, pi/2], cos(x_hi/D) <= cos(x) <= cos(x_lo/D).
    For any t in [0, pi/2], alternating Taylor series of cos(t):
      sum_{m=0}^{2M-1} (-1)^m t^(2m)/(2m)! <= cos(t) <= sum_{m=0}^{2M} (-1)^m t^(2m)/(2m)!
    """
    assert 0 <= x_lo <= x_hi
    M = 10  # degree 40; (pi/2)^40 / 40! < 10^-40
    G = 10**6
    DG = D * G

    def eval_cos_lower(t_int):
        # Lower bound on D * cos(t_int / D) using 2M terms (ending at m = 2M-1, negative)
        # t_int >= 0, t_int/D <= pi/2
        # Maintain exact rational t^(2m)/(2m)! via integer bounds scaled by DG
        # Actually compute term_m = DG * t_int^(2m) / (D^(2m) * (2m)!)
        total = DG  # m = 0 term is +1
        t_pow = 1
        d_pow = 1
        fact = 1
        t2 = t_int * t_int
        d2 = D * D
        for m in range(1, 2 * M):
            t_pow *= t2
            d_pow *= d2
            fact *= (2 * m - 1) * (2 * m)
            num = DG * t_pow
            den = d_pow * fact
            if m % 2 == 0:
                total += num // den
            else:
                total -= cdiv(num, den)
        return total // G

    def eval_cos_upper(t_int):
        # Upper bound on D * cos(t_int / D) using 2M+1 terms (ending at m = 2M, positive)
        total = DG
        t_pow = 1
        d_pow = 1
        fact = 1
        t2 = t_int * t_int
        d2 = D * D
        for m in range(1, 2 * M + 1):
            t_pow *= t2
            d_pow *= d2
            fact *= (2 * m - 1) * (2 * m)
            num = DG * t_pow
            den = d_pow * fact
            if m % 2 == 0:
                total += cdiv(num, den)
            else:
                total -= num // den
        return cdiv(total, G)

    lo = eval_cos_lower(x_hi)
    hi = eval_cos_upper(x_lo)
    assert lo <= hi
    return (lo, hi)


def cos_2pi_frac_bracket(a, N, pi_lo, pi_hi, D):
    """
    Rigorous integer bracket for D * cos(2*pi*a / N) using exact quadrant symmetry.
    """
    r = a % N
    # Use cos(2*pi*r/N) = cos(2*pi*(N-r)/N) so 0 <= 2*r <= N
    if 2 * r > N:
        r = N - r
    if r == 0:
        return (D, D)
    if 2 * r == N:
        return (-D, -D)
    if 4 * r == N:
        return (0, 0)
    if 4 * r < N:
        # 0 < 2*pi*r/N < pi/2
        x_lo = (2 * r * pi_lo) // N
        x_hi = cdiv(2 * r * pi_hi, N)
        return cos_on_quarter_bracket(x_lo, x_hi, D)
    else:
        # pi/2 < 2*pi*r/N < pi; cos(theta) = -cos(pi - theta)
        # pi - 2*pi*r/N = pi * (N - 2*r) / N
        s = N - 2 * r
        assert 0 < 2 * s < N
        x_lo = (s * pi_lo) // N
        x_hi = cdiv(s * pi_hi, N)
        lo, hi = cos_on_quarter_bracket(x_lo, x_hi, D)
        return (-hi, -lo)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def build_prime_torus_and_table(p, pi_lo, pi_hi, D):
    """
    For prime p == 2 (mod 3):
    1. Verify -3 is a non-square mod p and |T_p| = p + 1.
    2. Verify orbit sizes N_p(0) = 1, N_p(q) = p+1 for q != 0 by exhaustive enumeration.
    3. Find canonical generator g of T_p with g^((p+1)//3) = M_1 = (1 - sqrt(-3))/(1 + sqrt(-3)).
    4. Compute exact discrete logs d_k for M_k = (k - sqrt(-3))/(k + sqrt(-3)) = g^(d_k).
    5. Compute rigorous integer interval table lam[j][q] for D * lambda^(p)_j(q).
    """
    assert is_prime(p) and p % 3 == 2
    # Verify -3 is non-square mod p via Euler criterion
    assert pow((p - 3) % p, (p - 1) // 2, p) == p - 1

    # Exhaustive orbit count check for Q_p(u1, u2) = u1^2 + u1*u2 + u2^2 mod p
    counts = [0] * p
    for u1 in range(p):
        for u2 in range(p):
            q = (u1 * u1 + u1 * u2 + u2 * u2) % p
            counts[q] += 1
    assert counts[0] == 1
    for q in range(1, p):
        assert counts[q] == p + 1

    # Arithmetic in F_p(sqrt(-3)): elements are (a, b) representing a + b*sqrt(-3)
    def mul_t(x, y):
        return ((x[0] * y[0] - 3 * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def pow_t(x, e):
        res = (1, 0)
        base = x
        while e > 0:
            if e & 1:
                res = mul_t(res, base)
            base = mul_t(base, base)
            e >>= 1
        return res

    torus = [(a, b) for a in range(p) for b in range(p) if (a * a + 3 * b * b) % p == 1]
    assert len(torus) == p + 1

    # M_k = (k - sqrt(-3)) / (k + sqrt(-3)) = ((k^2 - 3)/(k^2 + 3), (-2k)/(k^2 + 3))
    M = []
    for k in range(p):
        den = (k * k + 3) % p
        assert den != 0
        inv_den = pow(den, p - 2, p)
        mk = (((k * k - 3) * inv_den) % p, ((-2 * k) * inv_den) % p)
        assert (mk[0] * mk[0] + 3 * mk[1] * mk[1]) % p == 1
        M.append(mk)

    # Find generator g of T_p with g^((p+1)//3) == M[1]
    gen = None
    order = p + 1
    for cand in torus:
        cur = (1, 0)
        seen = set()
        for _ in range(order):
            if cur in seen:
                break
            seen.add(cur)
            cur = mul_t(cur, cand)
        if len(seen) == order and pow_t(cand, order // 3) == M[1]:
            gen = cand
            break
    assert gen is not None

    # Discrete log table
    dlog = {}
    cur = (1, 0)
    for e in range(order):
        dlog[cur] = e
        cur = mul_t(cur, gen)
    dk = [dlog[M[k]] for k in range(p)]
    assert dk[0] == order // 2
    assert dk[1] == order // 3
    for k in range(1, p):
        assert (dk[k] + dk[p - k]) % order == 0

    # Precompute cos(2*pi*r / (p*(p+1))) brackets
    N = p * order
    cos_cache = {}
    for r in range(N):
        cos_cache[r] = cos_2pi_frac_bracket(r, N, pi_lo, pi_hi, D)

    # Build lam[j][q] for j in 1..p, q in 0..p-1
    lam = {}
    for j in range(1, p + 1):
        row = [(D, D)]  # q = 0: B_0^(p) = Pi_0^(p) has exact eigenvalue 1
        for q in range(1, p):
            s_lo = 0
            s_hi = 0
            for k in range(p):
                arg = (j * dk[k] * p - k * q * order) % N
                c_lo, c_hi = cos_cache[arg]
                s_lo += c_lo
                s_hi += c_hi
            # lambda = -sum cos(...)
            row.append((-s_hi, -s_lo))
        lam[j] = row
    return lam


# Embedded exact sparse integer dual certificates (S = 100000)
CERTIFICATES = [
    {
        "m": 34,
        "p1": 5,
        "p2": 11,
        "S": 100000,
        "l1_sum": 3167490,
        "nz": [
            (0, 1, 1816), (0, 4, -6667), (0, 7, -7044), (0, 10, 3101), (1, 1, -78), (1, 3, -6617),
            (1, 4, -4118), (2, 0, -2866), (2, 1, -2199), (2, 2, -4244), (2, 6, 2732), (2, 10, -606),
            (3, 0, -29), (3, 1, -1004), (3, 5, 3194), (3, 9, -4586), (3, 10, -1925), (4, 7, -3575),
            (4, 8, -5769),
        ],
    },
    {
        "m": 86,
        "p1": 5,
        "p2": 29,
        "S": 100000,
        "l1_sum": 8252100,
        "nz": [
            (0, 5, 179), (0, 8, -535), (0, 10, -1397), (0, 13, -5857), (0, 16, -5861), (0, 19, -1396),
            (0, 21, -516), (0, 24, 177), (1, 0, -952), (1, 3, -284), (1, 6, -1035), (1, 7, -1289),
            (1, 8, -140), (1, 9, -3444), (1, 10, -1775), (1, 11, -1951), (1, 12, -144), (1, 25, 877),
            (2, 1, -751), (2, 2, -1032), (2, 3, -2415), (2, 4, -498), (2, 5, -1984), (2, 8, -971),
            (2, 15, 349), (2, 16, 628), (2, 18, 857), (2, 28, -1124), (3, 1, -1124), (3, 11, 848),
            (3, 13, 636), (3, 14, 360), (3, 21, -972), (3, 24, -1972), (3, 25, -513), (3, 26, -2412),
            (3, 27, -1039), (3, 28, -749), (4, 0, -938), (4, 4, 863), (4, 6, 8), (4, 17, -154),
            (4, 18, -1942), (4, 19, -1785), (4, 20, -3450), (4, 21, -150), (4, 22, -1293), (4, 23, -1031),
            (4, 26, -280),
        ],
    },
    {
        "m": 266,
        "p1": 5,
        "p2": 89,
        "S": 100000,
        "l1_sum": 25135920,
        "nz": [
            (0, 1, 69), (0, 3, 58), (0, 6, 955), (0, 9, 1060), (0, 14, 200), (0, 15, 247),
            (0, 28, -269), (0, 31, -251), (0, 32, -30), (0, 36, -525), (0, 37, -344), (0, 38, -842),
            (0, 39, -67), (0, 41, -425), (0, 42, -628), (0, 43, -2393), (0, 44, -991), (0, 45, -976),
            (0, 46, -2369), (0, 47, -636), (0, 48, -423), (0, 50, -57), (0, 51, -845), (0, 52, -358),
            (0, 53, -532), (0, 57, -23), (0, 58, -229), (0, 61, -270), (0, 74, 238), (0, 75, 204),
            (0, 80, 1049), (0, 83, 950), (0, 86, 80), (0, 88, 73), (1, 10, -4), (1, 12, -186),
            (1, 18, -803), (1, 19, -599), (1, 20, -53), (1, 21, -802), (1, 22, -229), (1, 23, -163),
            (1, 24, -998), (1, 26, -476), (1, 27, -942), (1, 28, -318), (1, 29, -188), (1, 30, -631),
            (1, 31, -336), (1, 32, -334), (1, 33, -967), (1, 34, -166), (1, 35, -463), (1, 36, -455),
            (1, 39, -298), (1, 42, -314), (1, 44, -1), (1, 45, -277), (1, 48, -64), (1, 67, 423),
            (1, 77, 71), (1, 79, 76), (2, 1, -144), (2, 2, -1117), (2, 3, -360), (2, 4, -363),
            (2, 5, -899), (2, 6, -339), (2, 7, -408), (2, 8, -1019), (2, 9, -458), (2, 10, -513),
            (2, 11, -353), (2, 12, -309), (2, 13, -350), (2, 14, -272), (2, 15, -397), (2, 16, -448),
            (2, 17, -252), (2, 18, -97), (2, 20, -60), (2, 48, 367), (2, 51, 195), (2, 52, 206),
            (2, 54, 269), (2, 56, 421), (2, 60, 553), (2, 79, -69), (2, 82, -231), (2, 85, -290),
            (2, 86, -24), (2, 88, -302), (3, 1, -306), (3, 3, -30), (3, 4, -288), (3, 7, -229),
            (3, 10, -66), (3, 29, 542), (3, 33, 411), (3, 35, 275), (3, 37, 208), (3, 38, 202),
            (3, 41, 360), (3, 69, -57), (3, 71, -93), (3, 72, -252), (3, 73, -448), (3, 74, -398),
            (3, 75, -272), (3, 76, -348), (3, 77, -311), (3, 78, -348), (3, 79, -516), (3, 80, -457),
            (3, 81, -1021), (3, 82, -414), (3, 83, -340), (3, 84, -897), (3, 85, -365), (3, 86, -362),
            (3, 87, -1115), (3, 88, -145), (4, 10, 81), (4, 12, 67), (4, 22, 433), (4, 41, -61),
            (4, 44, -278), (4, 45, -2), (4, 47, -314), (4, 50, -299), (4, 53, -455), (4, 54, -456),
            (4, 55, -168), (4, 56, -968), (4, 57, -333), (4, 58, -341), (4, 59, -627), (4, 60, -195),
            (4, 61, -313), (4, 62, -939), (4, 63, -470), (4, 65, -999), (4, 66, -162), (4, 67, -233),
            (4, 68, -800), (4, 69, -50), (4, 70, -606), (4, 71, -800), (4, 77, -189),
        ],
    },
    {
        "m": 446,
        "p1": 5,
        "p2": 149,
        "S": 100000,
        "l1_sum": 42038106,
        "nz": [
            (0, 1, 178), (0, 4, 171), (0, 6, 87), (0, 7, 3), (0, 9, 837), (0, 15, 318),
            (0, 21, 389), (0, 29, 11), (0, 35, 15), (0, 38, -116), (0, 43, -275), (0, 44, -156),
            (0, 46, -17), (0, 47, -525), (0, 52, -205), (0, 56, -334), (0, 58, -945), (0, 59, -324),
            (0, 61, -479), (0, 62, -107), (0, 63, -431), (0, 64, -607), (0, 66, -512), (0, 67, -428),
            (0, 68, -536), (0, 70, -26), (0, 71, -155), (0, 72, -92), (0, 73, -1207), (0, 74, -61),
            (0, 75, -61), (0, 76, -1213), (0, 77, -62), (0, 78, -156), (0, 79, -22), (0, 81, -530),
            (0, 82, -449), (0, 83, -512), (0, 85, -606), (0, 86, -417), (0, 87, -121), (0, 88, -503),
            (0, 90, -334), (0, 91, -958), (0, 93, -326), (0, 97, -217), (0, 102, -513), (0, 103, -15),
            (0, 105, -147), (0, 106, -277), (0, 111, -118), (0, 114, 12), (0, 120, 7), (0, 128, 396),
            (0, 134, 302), (0, 140, 837), (0, 143, 92), (0, 145, 154), (0, 148, 165), (1, 0, -537),
            (1, 21, -20), (1, 25, -124), (1, 30, -353), (1, 32, -145), (1, 33, -534), (1, 34, -436),
            (1, 35, -213), (1, 36, -397), (1, 37, -320), (1, 38, -172), (1, 39, -271), (1, 40, -129),
            (1, 41, -317), (1, 42, -513), (1, 43, -194), (1, 44, -490), (1, 45, -668), (1, 46, -270),
            (1, 47, -50), (1, 48, -225), (1, 49, -227), (1, 50, -16), (1, 51, -385), (1, 53, -124),
            (1, 54, -593), (1, 55, -154), (1, 56, -686), (1, 57, -700), (1, 58, -25), (1, 60, -384),
            (1, 62, -31), (1, 63, -203), (1, 66, -79), (1, 69, -232), (1, 72, -120), (1, 103, 99),
            (1, 113, 82), (1, 118, 5), (1, 119, 11), (1, 121, 298), (1, 127, 214), (1, 129, 32),
            (2, 0, 333), (2, 1, -134), (2, 2, -509), (2, 3, -8), (2, 4, -256), (2, 5, -571),
            (2, 6, -137), (2, 8, -545), (2, 9, -151), (2, 10, -351), (2, 11, -634), (2, 12, -291),
            (2, 13, -245), (2, 14, -551), (2, 15, -146), (2, 16, -448), (2, 17, -280), (2, 18, -8),
            (2, 19, -102), (2, 20, -549), (2, 22, -111), (2, 23, -15), (2, 24, -311), (2, 25, -206),
            (2, 26, -735), (2, 27, -139), (2, 29, -463), (2, 32, -81), (2, 41, -152), (2, 47, -48),
            (2, 72, 67), (2, 78, 88), (2, 82, 135), (2, 84, 231), (2, 87, 67), (2, 88, 190),
            (2, 90, 323), (2, 93, 15), (2, 96, 314), (2, 100, 391), (2, 101, 102), (2, 102, 167),
            (2, 133, -88), (2, 136, -94), (2, 139, -316), (2, 140, -19), (2, 142, -58), (2, 143, -2),
            (2, 145, -181), (2, 147, -76), (2, 148, -145), (3, 0, 382), (3, 1, -137), (3, 2, -74),
            (3, 4, -171), (3, 6, -2), (3, 7, -53), (3, 9, -17), (3, 10, -319), (3, 13, -95),
            (3, 16, -84), (3, 47, 178), (3, 48, 99), (3, 49, 394), (3, 53, 317), (3, 56, 18),
            (3, 59, 310), (3, 61, 198), (3, 62, 66), (3, 65, 230), (3, 67, 138), (3, 71, 83),
            (3, 77, 64), (3, 102, -49), (3, 108, -152), (3, 117, -78), (3, 120, -454), (3, 122, -138),
            (3, 123, -739), (3, 124, -204), (3, 125, -317), (3, 126, -11), (3, 127, -109), (3, 128, -7),
            (3, 129, -565), (3, 130, -107), (3, 131, -11), (3, 132, -277), (3, 133, -440), (3, 134, -140),
            (3, 135, -555), (3, 136, -249), (3, 137, -294), (3, 138, -636), (3, 139, -348), (3, 140, -145),
            (3, 141, -543), (3, 143, -140), (3, 144, -575), (3, 145, -251), (3, 146, -17), (3, 147, -513),
            (3, 148, -136), (4, 0, -524), (4, 20, 36), (4, 22, 209), (4, 28, 288), (4, 30, 18),
            (4, 31, 3), (4, 36, 72), (4, 46, 102), (4, 77, -120), (4, 80, -234), (4, 83, -77),
            (4, 86, -203), (4, 87, -33), (4, 89, -375), (4, 91, -15), (4, 92, -706), (4, 93, -673),
            (4, 94, -156), (4, 95, -594), (4, 96, -119), (4, 98, -387), (4, 99, -16), (4, 100, -225),
            (4, 101, -217), (4, 102, -36), (4, 103, -265), (4, 104, -665), (4, 105, -483), (4, 106, -188),
            (4, 107, -507), (4, 108, -325), (4, 109, -134), (4, 110, -273), (4, 111, -176), (4, 112, -325),
            (4, 113, -400), (4, 114, -212), (4, 115, -436), (4, 116, -529), (4, 117, -145), (4, 119, -356),
            (4, 124, -126), (4, 128, -26),
        ],
    },
    {
        "m": 536,
        "p1": 5,
        "p2": 179,
        "S": 100000,
        "l1_sum": 50609202,
        "nz": [
            (0, 1, 359), (0, 4, 506), (0, 9, 756), (0, 10, 158), (0, 11, 165), (0, 14, 596),
            (0, 15, 251), (0, 19, 18), (0, 21, 437), (0, 29, 27), (0, 35, 97), (0, 52, -49),
            (0, 57, -30), (0, 58, -275), (0, 61, -209), (0, 62, -483), (0, 66, -35), (0, 67, -572),
            (0, 68, -587), (0, 71, -272), (0, 73, -511), (0, 74, -63), (0, 76, -600), (0, 77, -804),
            (0, 78, -1119), (0, 79, -457), (0, 82, -59), (0, 83, -796), (0, 85, -38), (0, 86, -600),
            (0, 88, -923), (0, 89, -171), (0, 90, -162), (0, 91, -926), (0, 93, -605), (0, 94, -39),
            (0, 96, -801), (0, 97, -79), (0, 100, -451), (0, 101, -1127), (0, 102, -807), (0, 103, -599),
            (0, 105, -61), (0, 106, -500), (0, 108, -277), (0, 111, -571), (0, 112, -578), (0, 113, -16),
            (0, 117, -491), (0, 118, -206), (0, 121, -262), (0, 122, -28), (0, 127, -46), (0, 144, 102),
            (0, 150, 21), (0, 155, 12), (0, 158, 445), (0, 160, 27), (0, 164, 260), (0, 165, 583),
            (0, 168, 167), (0, 169, 166), (0, 170, 744), (0, 175, 493), (0, 178, 359), (1, 0, -1162),
            (1, 18, -40), (1, 21, -71), (1, 22, -117), (1, 24, -57), (1, 27, -82), (1, 30, -21),
            (1, 34, -15), (1, 36, -205), (1, 37, -80), (1, 39, -391), (1, 40, -292), (1, 41, -120),
            (1, 42, -574), (1, 43, -179), (1, 45, -49), (1, 46, -303), (1, 47, -191), (1, 48, -648),
            (1, 50, -241), (1, 51, -434), (1, 53, -311), (1, 54, -443), (1, 55, -303), (1, 56, -249),
            (1, 57, -321), (1, 59, -161), (1, 60, -337), (1, 61, -167), (1, 62, -69), (1, 63, -475),
            (1, 64, -177), (1, 66, -419), (1, 67, -146), (1, 68, -245), (1, 69, -122), (1, 70, -219),
            (1, 71, -25), (1, 72, -349), (1, 74, -90), (1, 75, -345), (1, 77, -110), (1, 81, -115),
            (1, 84, -25), (1, 86, -26), (1, 87, -13), (1, 129, 18), (1, 133, 78), (1, 137, 7),
            (1, 139, 211), (1, 143, 25), (1, 151, 152), (1, 155, 100), (1, 159, 101), (1, 160, 21),
            (2, 0, 2097), (2, 2, -419), (2, 3, -289), (2, 4, -125), (2, 5, -398), (2, 6, -229),
            (2, 7, -28), (2, 8, -425), (2, 9, -225), (2, 10, -44), (2, 11, -409), (2, 12, -82),
            (2, 13, -226), (2, 14, -168), (2, 15, -317), (2, 16, -430), (2, 17, -244), (2, 18, -114),
            (2, 19, -135), (2, 20, -509), (2, 21, -122), (2, 22, -134), (2, 23, -551), (2, 24, -61),
            (2, 25, -62), (2, 26, -202), (2, 27, -217), (2, 28, -104), (2, 29, -392), (2, 30, -87),
            (2, 31, -318), (2, 32, -496), (2, 33, -27), (2, 34, -8), (2, 35, -202), (2, 37, -102),
            (2, 38, -71), (2, 40, -48), (2, 41, -106), (2, 44, -133), (2, 46, -111), (2, 48, -31),
            (2, 50, -36), (2, 53, -28), (2, 90, 203), (2, 96, 234), (2, 98, 43), (2, 102, 230),
            (2, 106, 317), (2, 108, 432), (2, 114, 123), (2, 116, 205), (2, 118, 23), (2, 120, 94),
            (2, 163, -165), (2, 165, -28), (2, 166, -176), (2, 167, -78), (2, 169, -93), (2, 172, -12),
            (2, 175, -104), (2, 178, -214), (3, 0, 2081), (3, 1, -218), (3, 4, -106), (3, 7, -22),
            (3, 10, -96), (3, 12, -78), (3, 13, -177), (3, 14, -28), (3, 16, -165), (3, 59, 88),
            (3, 61, 34), (3, 63, 210), (3, 65, 124), (3, 71, 432), (3, 73, 320), (3, 77, 235),
            (3, 81, 53), (3, 83, 242), (3, 89, 201), (3, 126, -28), (3, 129, -38), (3, 131, -31),
            (3, 133, -112), (3, 135, -131), (3, 138, -110), (3, 139, -55), (3, 141, -75), (3, 142, -106),
            (3, 144, -210), (3, 145, -8), (3, 146, -21), (3, 147, -487), (3, 148, -317), (3, 149, -94),
            (3, 150, -393), (3, 151, -107), (3, 152, -223), (3, 153, -208), (3, 154, -54), (3, 155, -61),
            (3, 156, -554), (3, 157, -132), (3, 158, -121), (3, 159, -507), (3, 160, -129), (3, 161, -108),
            (3, 162, -248), (3, 163, -431), (3, 164, -321), (3, 165, -170), (3, 166, -233), (3, 167, -78),
            (3, 168, -414), (3, 169, -48), (3, 170, -226), (3, 171, -427), (3, 172, -31), (3, 173, -220),
            (3, 174, -405), (3, 175, -120), (3, 176, -289), (3, 177, -421), (4, 0, -1087), (4, 19, 22),
            (4, 20, 110), (4, 24, 96), (4, 28, 156), (4, 36, 23), (4, 40, 213), (4, 42, 7),
            (4, 46, 81), (4, 50, 19), (4, 92, -15), (4, 93, -25), (4, 95, -22), (4, 98, -116),
            (4, 102, -115), (4, 104, -338), (4, 105, -85), (4, 107, -353), (4, 108, -19), (4, 109, -221),
            (4, 110, -132), (4, 111, -250), (4, 112, -150), (4, 113, -421), (4, 115, -183), (4, 116, -484),
            (4, 117, -70), (4, 118, -174), (4, 119, -335), (4, 120, -173), (4, 122, -322), (4, 123, -251),
            (4, 124, -305), (4, 125, -442), (4, 126, -310), (4, 128, -433), (4, 129, -240), (4, 131, -654),
            (4, 132, -196), (4, 133, -307), (4, 134, -60), (4, 136, -183), (4, 137, -576), (4, 138, -113),
            (4, 139, -288), (4, 140, -389), (4, 142, -70), (4, 143, -207), (4, 145, -15), (4, 149, -20),
            (4, 152, -82), (4, 155, -57), (4, 157, -119), (4, 158, -74), (4, 161, -43),
        ],
    },
]


def main():
    assert self_ast_audit()
    D = 10**18
    pi_lo, pi_hi = prove_pi_bracket(D)
    print("AST audit: PASS (zero floats, zero true division)")
    print("Machin pi bracket width (scaled by 10^18):", pi_hi - pi_lo)

    primes = sorted({c["p1"] for c in CERTIFICATES} | {c["p2"] for c in CERTIFICATES})
    lam_tables = {}
    for p in primes:
        lam_tables[p] = build_prime_torus_and_table(p, pi_lo, pi_hi, D)
    print("Verified prime norm-1 tori & exact orbit counts for primes:", primes)

    total_eigs_checked = 0
    total_assertions = 0
    for cert in CERTIFICATES:
        m = cert["m"]
        p1 = cert["p1"]
        p2 = cert["p2"]
        S = cert["S"]
        X = p1 * p2
        nz = cert["nz"]

        # 1. Verify odd-twin divisibility X | (m^2 - 1), m even >= 4, X == 1 (mod 3)
        assert m >= 4 and m % 2 == 0
        assert (m * m - 1) % X == 0
        assert X % 3 == 1
        total_assertions += 3

        # 2. Verify weighted l1 norm and strict elimination inequalities
        seen_q = set()
        l1_calc = 0
        for q1, q2, y in nz:
            assert 0 <= q1 < p1 and 0 <= q2 < p2
            assert (q1, q2) != (0, 0)
            assert (q1, q2) not in seen_q
            seen_q.add((q1, q2))
            n1 = 1 if q1 == 0 else (p1 + 1)
            n2 = 1 if q2 == 0 else (p2 + 1)
            l1_calc += abs(y) * n1 * n2
        assert l1_calc == cert["l1_sum"]
        # Core elimination inequality: (l1_sum / S) < m
        assert l1_calc < m * S
        # Strictly above-sqrt(3) threshold: (X * S / l1_sum)^2 > 3 <=> 3 * l1_sum^2 < X^2 * S^2
        assert 3 * l1_calc * l1_calc < X * X * S * S
        total_assertions += 3

        # 3. Verify PSD lower bound on EVERY joint torus eigenstate in V_0(X)
        lam1 = lam_tables[p1]
        lam2 = lam_tables[p2]
        dim_v0 = 0
        min_lo = None
        for j1 in range(1, p1 + 1):
            for j2 in range(1, p2 + 1):
                if (j1 + j2) % 3 != 0:
                    continue
                dim_v0 += 1
                acc_lo = 0
                acc_hi = 0
                for q1, q2, y in nz:
                    prod_iv = iv_mul_scaled(lam1[j1][q1], lam2[j2][q2], D)
                    term_iv = iv_scale_int(prod_iv, y)
                    acc_lo += term_iv[0]
                    acc_hi += term_iv[1]
                # Must prove acc_lo >= S * D
                assert acc_lo >= S * D, (
                    f"Eigenvalue bound failed at X={X}, j=({j1},{j2}): {acc_lo} < {S * D}"
                )
                if min_lo is None or acc_lo < min_lo:
                    min_lo = acc_lo
                total_eigs_checked += 1
                total_assertions += 1
        assert dim_v0 == (X + 2) // 3
        total_assertions += 1

        # Print integer-formatted summary (6 decimal places via integer scaling)
        min_eig_1e6 = (min_lo * 10**6) // (S * D)
        lcert_1e6 = (X * S * 10**6) // l1_calc
        print(
            f"PASS X={X:3d} ({p1}*{p2:3d}), m={m:3d}, dim(V0)={dim_v0:3d}, "
            f"nnz={len(nz):3d}, l1={l1_calc:8d} < {m*S:8d}, "
            f"min_eig>={min_eig_1e6 // 10**6}.{min_eig_1e6 % 10**6:06d}, "
            f"L_cert={lcert_1e6 // 10**6}.{lcert_1e6 % 10**6:06d} > sqrt(3)"
        )

    print(f"ALL 5 MODULI VERIFIED: {total_eigs_checked} exact eigenvalue lower bounds, {total_assertions} core assertions PASS.")


if __name__ == "__main__":
    main()
