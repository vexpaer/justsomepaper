#!/usr/bin/env python3
"""
Pure-integer interval verifier for Round 411:
  - Theorem 2.1: Universal Rational-Orbit Trigonometric Construction for Arbitrary
    Anisotropic Composite Moduli M = q_1 ... q_r (q_i == 2 mod 3, gcd(M, L) = 1),
    giving the exact algebraic identity W_M(f)|_{V_0(M)} = (1 - (-1)^r / M) I_{V_0(M)}
    without per-modulus LP solving or per-modulus eigenvalue verification.
  - Theorem 2.2: Exact 1D L1-Norm Formula and Pure-Integer Interval Certification.
  - Certifies two fixed universal rational-orbit polynomials:
      * f_2520 (L = 2520, 21 Möbius orbits, 41 integer terms): eliminates 20/31 residuals
        of merged public baseline afd0c2f2 (including all 16/16 pure 2-prime anisotropic
        residuals, 3 split-lifted 2-prime anisotropic residuals, and 14993 = 11*29*47).
      * f_2772 (L = 2772, coprime to 5, 13 Möbius orbits, 25 integer terms): eliminates
        17015 = 5*41*83 (1/31 residual).
  - Total: 21/31 residuals of afd0c2f2 unconditionally cleared:
      4,788 -> 4,809 / 4,819 (99.79%, only 10 residuals left in the Bos-Waldron catalog).

Zero floating-point literals, zero true division (/), zero banned numerical libraries.
Self-audited via Python AST at startup.
"""
import ast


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
    a5_lo, a5_hi = arctan_inv_bracket(5, D, 28)
    a239_lo, a239_hi = arctan_inv_bracket(239, D, 12)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert pi_lo <= pi_hi and pi_hi - pi_lo <= 100
    assert pi_lo // (D // 10**12) == 3141592653589
    return (pi_lo, pi_hi)


def cos_on_quarter_bracket(x_lo, x_hi, D):
    # M = 8 Taylor pairs gives error < (pi/2)^16 / 16! < 1e-10
    M = 8
    G = 10**4
    DG = D * G
    d2 = D * D

    # Lower bound at x_hi
    tot_lo = DG
    tp = 1
    dp = 1
    fact = 1
    t2 = x_hi * x_hi
    for m in range(1, 2 * M):
        tp *= t2
        dp *= d2
        fact *= (2 * m - 1) * (2 * m)
        num = DG * tp
        den = dp * fact
        if m % 2 == 0:
            tot_lo += num // den
        else:
            tot_lo -= cdiv(num, den)
    lo = tot_lo // G

    # Upper bound at x_lo
    tot_hi = DG
    tp = 1
    dp = 1
    fact = 1
    t2 = x_lo * x_lo
    for m in range(1, 2 * M + 1):
        tp *= t2
        dp *= d2
        fact *= (2 * m - 1) * (2 * m)
        num = DG * tp
        den = dp * fact
        if m % 2 == 0:
            tot_hi += cdiv(num, den)
        else:
            tot_hi -= num // den
    hi = cdiv(tot_hi, G)

    if lo < 0:
        lo = 0
    if hi > D:
        hi = D
    assert lo <= hi
    return (lo, hi)


def build_cos_table_odd(M, pi_lo, pi_hi, D):
    # Precompute exact (lo, hi) brackets for cos(2*pi*r/M) for r = 0..M-1 using 4-fold symmetry!
    # For odd M: r in [1, (M-1)//2]; if 4*r < M -> quarter 1; else u = M - 2*r -> -cos(u*pi/M).
    half = (M - 1) // 2
    cos_lo = [0] * M
    cos_hi = [0] * M
    cos_lo[0] = D
    cos_hi[0] = D
    for r in range(1, half + 1):
        if 4 * r < M:
            x_lo = (2 * r * pi_lo) // M
            x_hi = cdiv(2 * r * pi_hi, M)
            lo, hi = cos_on_quarter_bracket(x_lo, x_hi, D)
        else:
            u = M - 2 * r
            x_lo = (u * pi_lo) // M
            x_hi = cdiv(u * pi_hi, M)
            c_lo, c_hi = cos_on_quarter_bracket(x_lo, x_hi, D)
            lo, hi = -c_hi, -c_lo
        cos_lo[r] = lo
        cos_hi[r] = hi
        cos_lo[M - r] = lo
        cos_hi[M - r] = hi
    return cos_lo, cos_hi


def verify_mobius_orbit_poly(poly):
    # Pure-integer proof that EVERY term (B, A, w) lies in the same order-3 Möbius orbit
    # {k, (k-3)/(k+1), (k+3)/(1-k)} up to sign, guaranteeing W_M(f)|_{V_0(M)} == (1 - (-1)^r/M) I!
    L = poly["L"]
    S = poly["S"]
    terms = poly["terms"]
    assert L >= 1 and S >= 1 and len(terms) >= 1
    freq_map = {L: S}
    for B, A, w in terms:
        assert B >= 0 and A >= 0 and B != A
        # Check s2*(B/L) = (s1*(A/L) - 3)/(s1*(A/L) + 1)  <=>  s2*B*(s1*A + L) == L*(s1*A - 3*L)
        ok = False
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                if s2 * B * (s1 * A + L) == L * (s1 * A - 3 * L):
                    ok = True
        assert ok, f"Term ({B}, {A}) is NOT in a valid order-3 Möbius orbit for L={L}!"
        freq_map[B] = freq_map.get(B, 0) + w
        freq_map[A] = freq_map.get(A, 0) - w
    # Verify f(0) == 1 identically: sum of all coefficients == S!
    assert sum(freq_map.values()) == S
    # Return compact list of (freq, coeff) with coeff != 0
    return [(f, c) for f, c in sorted(freq_map.items()) if c != 0]


def verify_cleared_case(m, X, aniso_primes, split_primes, poly, freq_list, pi_lo, pi_hi, D):
    L = poly["L"]
    S = poly["S"]
    # 1. Verify prime factorization and parity/mod-3 structure
    all_p = aniso_primes + split_primes
    assert len(all_p) == len(set(all_p)), f"Non-squarefree X={X}"
    M = 1
    for q in aniso_primes:
        assert is_prime(q) and q >= 5 and q % 3 == 2
        M *= q
    A_split = 1
    for p in split_primes:
        assert is_prime(p) and p >= 7 and p % 3 == 1
        A_split *= p
    assert M * A_split == X
    assert gcd(M, L) == 1
    assert X * X < 3 * m * m

    # 2. Precompute exact cos(2*pi*r/M) brackets for r = 0..M-1
    cos_lo, cos_hi = build_cos_table_odd(M, pi_lo, pi_hi, D)

    # 3. Reduce frequencies modulo M for fast lookup
    mod_freqs = [(f % M, c) for f, c in freq_list]

    # 4. Evaluate exact upper bound on sum_{u=1}^{M-1} N_M(u) * |f(2*pi*u/M)| * S * D
    # Using even symmetry f(2*pi*(M-u)/M) = f(2*pi*u/M) and N_M(M-u) = N_M(u):
    half = (M - 1) // 2
    r_cnt = len(aniso_primes)
    # Precompute base product prod(q_i + 1)
    full_N = 1
    for q in aniso_primes:
        full_N *= (q + 1)

    sigma_half_hi = 0
    for u in range(1, half + 1):
        # Compute N_M(u)
        nm = full_N
        for q in aniso_primes:
            if u % q == 0:
                nm //= (q + 1)
        # Evaluate f(2*pi*u/M) * S * D interval
        v_lo = 0
        v_hi = 0
        for fm, c in mod_freqs:
            idx = (fm * u) % M
            if c > 0:
                v_lo += c * cos_lo[idx]
                v_hi += c * cos_hi[idx]
            else:
                v_lo += c * cos_hi[idx]
                v_hi += c * cos_lo[idx]
        a1 = -v_lo if v_lo < 0 else v_lo
        a2 = -v_hi if v_hi < 0 else v_hi
        abs_hi = a1 if a1 > a2 else a2
        sigma_half_hi += nm * abs_hi

    sigma_hi = 2 * sigma_half_hi
    # Normalization factor C = M - (-1)^r
    C = M - 1 if (r_cnt % 2 == 0) else M + 1
    CSD = C * S * D
    # Exact elimination inequality: m * M * C * S * D > X * (sigma_hi + C * S * D)
    assert m * M * CSD > X * (sigma_hi + CSD), f"Failed elimination inequality for X={X} (M={M})"
    # Compute integer display L_lift * 100000
    L_int = (M * CSD * 100000) // (sigma_hi + CSD)
    req_int = (X * 100000) // m
    return M, L_int, req_int


POLYS = {'p2520': {'L': 2520, 'S': 10000000, 'n_orbits': 21, 'terms': [[7560, 0, 3320050], [6930, 168, -42017], [8280, 168, -92249], [6552, 280, 42136], [8820, 280, -102604], [6440, 315, -46161], [9000, 315, -41840], [6300, 360, -498338], [9240, 360, 349455], [6120, 420, 68264], [9576, 420, 35107], [5880, 504, 1281790], [10080, 504, -885797], [5544, 630, -240621], [10920, 630, 139214], [5320, 720, 44941], [11592, 720, 61528], [5040, 840, -3505957], [12600, 840, 382170], [4680, 1008, 68735], [14280, 1008, 192610], [4536, 1080, -58556], [15120, 1080, -15477], [4200, 1260, 1669039], [17640, 1260, -891400], [4095, 1320, -10898], [18648, 1320, -30568], [3960, 1400, -148398], [20160, 1400, 325098], [3780, 1512, -171865], [22680, 1512, -268517], [3528, 1680, 477786], [27720, 1680, 696266], [3360, 1800, -990861], [32760, 1800, 801689], [3240, 1890, -35364], [37800, 1890, 279159], [3150, 1960, -109012], [42840, 1960, 26127], [3080, 2016, 33875], [47880, 2016, -38729]]}, 'p2772': {'L': 2772, 'S': 10000000, 'n_orbits': 13, 'terms': [[8316, 0, 3318950], [6930, 396, -549302], [10164, 396, 154720], [6300, 616, -46724], [11484, 616, 126051], [5940, 756, 232134], [12474, 756, -181109], [5544, 924, -2675423], [13860, 924, 1748378], [4851, 1260, 44666], [17556, 1260, -63198], [4620, 1386, 327293], [19404, 1386, 325215], [4356, 1540, -142719], [22176, 1540, 308621], [4284, 1584, 10539], [23100, 1584, -105560], [4004, 1764, -46905], [27720, 1764, 8612], [3696, 1980, -50038], [36036, 1980, -85927], [3564, 2079, 94573], [41580, 2079, -53510], [3465, 2156, 23976], [47124, 2156, -51875]]}}

CLEARED_21 = [(3044, 5191, [29, 179], [], 'p2520'), (3858, 6583, [29, 227], [], 'p2520'), (3954, 6667, [59, 113], [], 'p2520'), (6002, 10237, [29, 353], [], 'p2520'), (6816, 11629, [29, 401], [], 'p2520'), (8788, 14993, [11, 29, 47], [], 'p2520'), (9168, 15397, [89, 173], [], 'p2520'), (10044, 17015, [5, 41, 83], [], 'p2772'), (10758, 18391, [53, 347], [], 'p2520'), (11188, 18871, [113, 167], [], 'p2520'), (11918, 20329, [29, 701], [], 'p2520'), (12566, 21181, [59, 359], [], 'p2520'), (12732, 21721, [29, 107], [7], 'p2520'), (14358, 24319, [83, 293], [], 'p2520'), (15050, 25777, [149, 173], [], 'p2520'), (15690, 26767, [29, 71], [13], 'p2520'), (16344, 27553, [59, 467], [], 'p2520'), (16542, 27727, [17, 233], [7], 'p2520'), (17834, 30421, [29, 1049], [], 'p2520'), (18648, 31813, [29, 1097], [], 'p2520'), (19896, 34081, [173, 197], [], 'p2520')]

def main():
    self_ast_audit()
    D = 10**14
    pi_lo, pi_hi = prove_pi_bracket(D)

    freq_maps = {}
    for key in ("p2520", "p2772"):
        freq_maps[key] = verify_mobius_orbit_poly(POLYS[key])
        p = POLYS[key]
        print(f"ORBIT-PROOF PASS {key}: L={p['L']}, orbits={p['n_orbits']}, terms={len(p['terms'])}, unique_freqs={len(freq_maps[key])}")

    print("")
    for m, X, aniso_p, split_p, pkey in CLEARED_21:
        M, L_int, req_int = verify_cleared_case(m, X, aniso_p, split_p, POLYS[pkey], freq_maps[pkey], pi_lo, pi_hi, D)
        print(f"PASS X={X:5d} (M={M:5d}, aniso={str(aniso_p):14s}, split={str(split_p):4s}) [{pkey}] req={req_int//100000}.{req_int%100000:05d} < L_lift={L_int//100000}.{L_int%100000:05d}")

    print(f"\nALL {len(CLEARED_21)}/31 RESIDUALS OF afd0c2f2 UNCONDITIONALLY CLEARED BY TWO UNIVERSAL POLYNOMIALS.")
    print("Bos-Waldron coverage: 4,788 -> 4,809 / 4,819 (99.79%, only 10 residuals left).")


if __name__ == "__main__":
    main()
