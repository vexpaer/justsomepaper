#!/usr/bin/env python3
"""
Round 406 Pure-Integer Zero-Float Verifier
Unified Mixed-Type Product-Torus Character Diagonalization & Exact Rational Dual Certificates
for Mixed (X=595, 2261), Purely Split (X=2071), and Purely Anisotropic (X=1537) r=0 Moduli.

Self-AST-audited: zero float/complex literals, zero float/math/numpy/decimal/fractions
imports or calls, and zero true-division (/) operators anywhere in this file.
"""

import ast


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
    assert b > 0
    return -((-a) // b)


def iv_scale_int(iv, k):
    if k >= 0:
        return (iv[0] * k, iv[1] * k)
    return (iv[1] * k, iv[0] * k)


def iv_mul_scaled(iv1, iv2, D):
    a, b = iv1
    c, d = iv2
    prods = (a * c, a * d, b * c, b * d)
    return (min(prods) // D, cdiv(max(prods), D))


def isqrt_int(n):
    """Pure-integer floor square root via Newton iteration with exact post-condition."""
    assert n >= 0
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            break
        x = y
    assert x * x <= n < (x + 1) * (x + 1)
    return x


def sqrt_bracket(p, D):
    """Rigorous integer bracket [lo, hi] for D * sqrt(p)."""
    lo = isqrt_int(p * D * D)
    hi = lo if lo * lo == p * D * D else lo + 1
    assert lo * lo <= p * D * D <= hi * hi
    return (lo, hi)


def arctan_inv_bracket(q, D, n_terms):
    assert q >= 5 and n_terms >= 2 and n_terms % 2 == 0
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
            lo_sum += t_lo
            hi_sum += t_hi
        else:
            lo_sum -= t_hi
            hi_sum -= t_lo
        q_pow *= q2
    next_denom = (2 * n_terms + 1) * q_pow
    next_hi = cdiv(DG, next_denom)
    final_lo = lo_sum // G
    final_hi = cdiv(hi_sum + next_hi, G)
    assert final_lo <= final_hi
    return (final_lo, final_hi)


def prove_pi_bracket(D):
    a5_lo, a5_hi = arctan_inv_bracket(5, D, 40)
    a239_lo, a239_hi = arctan_inv_bracket(239, D, 16)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert pi_lo <= pi_hi and pi_hi - pi_lo <= 100
    assert pi_lo // (D // 10**12) == 3141592653589
    return (pi_lo, pi_hi)


def cos_on_quarter_bracket(x_lo, x_hi, D):
    assert 0 <= x_lo <= x_hi
    M = 10
    G = 10**6
    DG = D * G

    def eval_cos_lower(t_int):
        total = DG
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
    r = a % N
    if 2 * r > N:
        r = N - r
    if r == 0:
        return (D, D)
    if 2 * r == N:
        return (-D, -D)
    if 4 * r == N:
        return (0, 0)
    if 4 * r < N:
        x_lo = (2 * r * pi_lo) // N
        x_hi = cdiv(2 * r * pi_hi, N)
        return cos_on_quarter_bracket(x_lo, x_hi, D)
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


def build_prime_spec_int(p, pi_lo, pi_hi, D):
    """
    Build exact pure-integer interval eigenvalue tables for prime p != 3:
    - If p == 2 (mod 3): anisotropic norm-1 torus T_p (order p+1), orbits q in {0..p-1}.
    - If p == 1 (mod 3): split torus T_p (order p-1) + Fourier swap, orbits 0, -1 (iso), 1..(p-1)//2.
    Returns (states_jmod3, orbit_sizes_dict, lam_dict) where lam_dict[state_idx][orbit_label] = (lo, hi).
    """
    assert is_prime(p) and p >= 5
    inv6 = pow(6, p - 2, p)
    # Exhaustive orbit-count verification of Q_p(u1, u2) = 6^-1 (u1^2 + u1*u2 + u2^2) mod p
    counts = [0] * p
    for u1 in range(p):
        for u2 in range(p):
            q = (inv6 * (u1 * u1 + u1 * u2 + u2 * u2)) % p
            counts[q] += 1

    if p % 3 == 2:
        assert pow((p - 3) % p, (p - 1) // 2, p) == p - 1
        assert counts[0] == 1
        for q in range(1, p):
            assert counts[q] == p + 1

        def mul_t(x, y):
            return ((x[0] * y[0] - 3 * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

        def pow_t(x, e):
            res, base = (1, 0), x
            while e > 0:
                if e & 1:
                    res = mul_t(res, base)
                base = mul_t(base, base)
                e >>= 1
            return res

        torus = [(a, b) for a in range(p) for b in range(p) if (a * a + 3 * b * b) % p == 1]
        assert len(torus) == p + 1
        M = []
        for k in range(p):
            inv_den = pow((k * k + 3) % p, p - 2, p)
            M.append((((k * k - 3) * inv_den) % p, ((-2 * k) * inv_den) % p))
        order = p + 1
        gen = None
        for cand in torus:
            cur, seen = (1, 0), set()
            for _ in range(order):
                if cur in seen:
                    break
                seen.add(cur)
                cur = mul_t(cur, cand)
            if len(seen) == order and pow_t(cand, order // 3) == M[1]:
                gen = cand
                break
        assert gen is not None
        dlog, cur = {}, (1, 0)
        for e in range(order):
            dlog[cur] = e
            cur = mul_t(cur, gen)
        dk = [dlog[M[k]] for k in range(p)]
        assert dk[0] == order // 2 and dk[1] == order // 3

        N = p * order
        cos_cache = {r: cos_2pi_frac_bracket(r, N, pi_lo, pi_hi, D) for r in range(N)}
        states_jmod3 = [j % 3 for j in range(1, p + 1)]
        orbit_sizes = {0: 1}
        for q in range(1, p):
            orbit_sizes[q] = p + 1
        lam = []
        for j in range(1, p + 1):
            row = {0: (D, D)}
            for q in range(1, p):
                s_lo = 0
                s_hi = 0
                for k in range(p):
                    arg = (j * dk[k] * p - k * q * order) % N
                    c_lo, c_hi = cos_cache[arg]
                    s_lo += c_lo
                    s_hi += c_hi
                row[q] = (-s_hi, -s_lo)
            lam.append(row)
        return states_jmod3, orbit_sizes, lam
    else:
        # Split prime p == 1 (mod 3)
        assert p % 3 == 1
        assert counts[0] == 2 * p - 1  # {0} plus two isotropic rays of size p-1
        for q in range(1, p):
            assert counts[q] == p - 1
        s_list = [x for x in range(1, p) if (x * x + 3) % p == 0]
        assert len(s_list) == 2
        s = s_list[0]
        m1 = ((1 - s) * pow(1 + s, p - 2, p)) % p
        assert pow(m1, 3, p) == 1 and m1 != 1
        order = p - 1
        gen = None
        for cand in range(2, p):
            if len({pow(cand, e, p) for e in range(order)}) == order and pow(cand, order // 3, p) == m1:
                gen = cand
                break
        assert gen is not None
        dlog = {pow(gen, e, p): e for e in range(order)}
        dk = {}
        for k in range(p):
            if (k + s) % p == 0 or (k - s) % p == 0:
                continue
            mk = ((k - s) * pow(k + s, p - 2, p)) % p
            dk[k] = dlog[mk]
        assert len(dk) == p - 2

        cos_ord = {r: cos_2pi_frac_bracket(r, order, pi_lo, pi_hi, D) for r in range(order)}
        cos_p = {r: cos_2pi_frac_bracket(r, p, pi_lo, pi_hi, D) for r in range(p)}
        sq_lo, sq_hi = sqrt_bracket(p, D)

        half = (p - 1) // 2
        states_jmod3 = [j % 3 for j in range(1, p - 1)] + [0, 0]
        orbit_sizes = {0: 1, -1: 2 * (p - 1)}
        for q in range(1, half + 1):
            orbit_sizes[q] = 2 * (p - 1)

        lam = []
        # 1D character eigenstates j = 1..p-2
        for j in range(1, p - 1):
            row = {0: (D, D), -1: (-2 * D, -2 * D)}
            for q in range(1, half + 1):
                s_lo = 0
                s_hi = 0
                for k, e in dk.items():
                    c1 = cos_ord[(j * e) % order]
                    c2 = cos_p[(k * q) % p]
                    p_lo, p_hi = iv_mul_scaled(c1, c2, D)
                    s_lo += 2 * p_lo
                    s_hi += 2 * p_hi
                row[q] = (s_lo, s_hi)
            lam.append(row)

        # 2D Legendre eigenstates w+ and w- (both in V0(p))
        row_wp = {0: (D, D), -1: ((p - 2) * D + sq_lo, (p - 2) * D + sq_hi)}
        row_wm = {0: (D, D), -1: ((p - 2) * D - sq_hi, (p - 2) * D - sq_lo)}
        fac_wp = (2 * (sq_lo - D), 2 * (sq_hi - D))
        fac_wm = (-2 * (sq_hi + D), -2 * (sq_lo + D))
        for q in range(1, half + 1):
            csq = cos_p[(s * q) % p]
            row_wp[q] = iv_mul_scaled(fac_wp, csq, D)
            row_wm[q] = iv_mul_scaled(fac_wm, csq, D)
        lam.append(row_wp)
        lam.append(row_wm)
        return states_jmod3, orbit_sizes, lam


# Embedded exact sparse integer dual certificates (S = 1,000,000)
CERTIFICATES = [
    {
        "m": 356,
        "primes": [5, 7, 17],
        "S": 1000000,
        "l1_sum": 351393036,
        "nz": [
            (0, 0, 8, -6801), (0, 0, 9, -13017), (0, -1, 0, -501500), (0, -1, 8, -3401), (0, -1, 9, -6509),
            (1, 0, 3, -16032), (1, 0, 4, -14915), (1, 0, 5, -25065), (1, 0, 6, -27851), (1, 0, 7, -15047),
            (1, 0, 8, -8490), (1, 0, 13, 29905), (1, 0, 15, 2780), (1, -1, 3, -8016), (1, -1, 4, -7458),
            (1, -1, 5, -12532), (1, -1, 6, -13925), (1, -1, 7, -7523), (1, -1, 8, -4245), (1, -1, 13, 14953),
            (1, -1, 15, 1390), (2, 0, 1, -25271), (2, 0, 2, -30487), (2, 0, 3, -16512), (2, 0, 5, -9386),
            (2, 0, 9, 660), (2, 0, 12, 8914), (2, -1, 1, -12635), (2, -1, 2, -15244), (2, -1, 3, -8256),
            (2, -1, 5, -4693), (2, -1, 9, 330), (2, -1, 12, 4457), (3, 0, 5, 8162), (3, 0, 8, 1290),
            (3, 0, 12, -8750), (3, 0, 14, -14008), (3, 0, 15, -30736), (3, 0, 16, -23401), (3, -1, 5, 4081),
            (3, -1, 8, 645), (3, -1, 12, -4375), (3, -1, 14, -7004), (3, -1, 15, -15368), (3, -1, 16, -11701),
            (4, 0, 4, 28503), (4, 0, 9, -6917), (4, 0, 10, -13299), (4, 0, 11, -28064), (4, 0, 12, -25737),
            (4, 0, 13, -16468), (4, 0, 14, -16892), (4, -1, 4, 14252), (4, -1, 9, -3458), (4, -1, 10, -6650),
            (4, -1, 11, -14032), (4, -1, 12, -12868), (4, -1, 13, -8234), (4, -1, 14, -8446),
        ],
    },
    {
        "m": 900,
        "primes": [29, 53],
        "S": 1000000,
        "l1_sum": 861770622,
        "nz": [
            (0, 1, 5907), (0, 3, 823), (0, 5, 478), (0, 9, 677), (0, 10, 3251), (0, 11, -217),
            (0, 12, -948), (0, 15, -489), (0, 16, -2288), (0, 19, -2852), (0, 22, -7164), (0, 25, -1996),
            (0, 26, -6670), (0, 27, -6395), (0, 28, -2397), (0, 31, -7141), (0, 34, -2647), (0, 37, -2340),
            (0, 38, -436), (0, 41, -1003), (0, 42, -28), (0, 43, 3282), (0, 44, 218), (0, 48, 485),
            (0, 50, 671), (0, 52, 6090), (1, 2, 1770), (1, 13, -91), (1, 15, -145), (1, 16, -607),
            (1, 18, -1565), (1, 20, -161), (1, 21, -3513), (1, 22, -1980), (1, 23, -879), (1, 24, -1577),
            (1, 25, -841), (1, 26, -1364), (1, 27, -1605), (1, 28, -309), (1, 29, -1868), (1, 30, -617),
            (1, 34, -337), (1, 36, -191), (1, 49, 464), (2, 14, -89), (2, 17, -1550), (2, 19, -1274),
            (2, 20, -2034), (2, 21, -2769), (2, 22, -1322), (2, 23, -718), (2, 24, -965), (2, 25, -1213),
            (2, 26, -2018), (2, 27, -591), (2, 28, -708), (2, 29, -2472), (2, 32, -615), (2, 45, 293),
            (2, 46, 98), (2, 48, 1528), (2, 50, 214), (3, 2, 158), (3, 13, -164), (3, 14, -805),
            (3, 16, -730), (3, 17, -1726), (3, 18, -561), (3, 19, -3129), (3, 21, -1288), (3, 22, -1786),
            (3, 23, -542), (3, 24, -134), (3, 25, -3392), (3, 28, -1551), (3, 47, 2800), (3, 51, 354),
            (4, 9, -216), (4, 10, -76), (4, 12, -423), (4, 14, -97), (4, 15, -3209), (4, 16, -796),
            (4, 18, -1818), (4, 19, -1658), (4, 20, -562), (4, 21, -2397), (4, 22, -80), (4, 23, -1332),
            (4, 24, -1727), (4, 25, -77), (4, 27, -107), (4, 44, 492), (4, 46, 1075), (4, 49, 397),
            (5, 0, -206), (5, 5, -547), (5, 8, -75), (5, 11, -50), (5, 14, -3604), (5, 17, -2666),
            (5, 18, -1344), (5, 19, -847), (5, 20, -3442), (5, 21, -1062), (5, 22, -1337), (5, 23, -996),
            (5, 28, -357), (5, 29, -115), (5, 39, 351), (5, 40, 130), (5, 47, 358), (6, 7, -291),
            (6, 8, -1116), (6, 10, -2201), (6, 11, -345), (6, 12, -507), (6, 13, -3366), (6, 14, -568),
            (6, 15, -1330), (6, 16, -2716), (6, 17, -934), (6, 19, -2069), (6, 20, -269), (6, 21, -339),
            (6, 25, -240), (6, 38, 755), (6, 42, 626), (6, 44, 1320), (7, 0, 594), (7, 4, -149),
            (7, 6, -338), (7, 9, -1763), (7, 10, -230), (7, 11, -1355), (7, 12, -1435), (7, 13, -502),
            (7, 14, -924), (7, 15, -1725), (7, 16, -533), (7, 18, -2767), (7, 19, -175), (7, 21, -85),
            (7, 24, -486), (7, 39, 312), (7, 40, 1100), (7, 43, 404), (8, 2, -618), (8, 7, -522),
            (8, 8, -2257), (8, 9, -1858), (8, 11, -2496), (8, 12, -2064), (8, 14, -2695), (8, 15, -505),
            (8, 16, -1822), (8, 17, -2069), (8, 23, -257), (8, 38, 324), (8, 39, 75), (8, 42, 2014),
            (8, 52, -173), (9, 0, 797), (9, 1, -1611), (9, 2, -139), (9, 5, -2097), (9, 6, -331),
            (9, 7, -3157), (9, 8, -102), (9, 10, -5433), (9, 11, -822), (9, 12, -765), (9, 13, -1710),
            (9, 14, -223), (9, 15, -939), (9, 18, -715), (9, 22, -54), (9, 33, 629), (9, 35, 906),
            (9, 39, 420), (9, 41, 1593), (10, 4, -1406), (10, 5, -1844), (10, 6, -638), (10, 8, -2375),
            (10, 9, -2537), (10, 10, -1822), (10, 11, -1147), (10, 12, -1752), (10, 15, -57), (10, 17, -200),
            (10, 30, 850), (10, 31, 458), (10, 34, 1532), (10, 50, -376), (11, 2, -2884), (11, 3, -2337),
            (11, 4, -114), (11, 5, -1253), (11, 6, -1172), (11, 7, -1429), (11, 8, -2634), (11, 9, -551),
            (11, 10, -1373), (11, 11, -1567), (11, 16, -34), (11, 27, 452), (11, 29, 721), (11, 30, 370),
            (11, 33, 91), (11, 36, 88), (11, 37, 734), (11, 49, -503), (11, 52, -113), (12, 1, -729),
            (12, 2, -463), (12, 3, -621), (12, 4, -2427), (12, 5, -1639), (12, 6, -1009), (12, 7, -2422),
            (12, 9, -2735), (12, 10, -1085), (12, 13, -1009), (12, 28, 1049), (12, 29, 373), (12, 30, 567),
            (12, 35, 247), (12, 38, 1015), (12, 48, -638), (12, 49, -673), (12, 51, -1279), (12, 52, -153),
            (13, 0, -1030), (13, 1, -732), (13, 2, -2212), (13, 3, -2819), (13, 4, -1918), (13, 5, -316),
            (13, 6, -3062), (13, 7, -715), (13, 8, -5), (13, 9, -1282), (13, 12, -1037), (13, 23, 47),
            (13, 25, 171), (13, 29, 534), (13, 31, 296), (13, 47, -1111), (13, 50, -1463), (13, 52, -2470),
            (14, 1, -442), (14, 2, -2723), (14, 3, -838), (14, 4, -107), (14, 5, -4270), (14, 7, -449),
            (14, 9, -328), (14, 18, 174), (14, 24, 1289), (14, 28, 786), (14, 30, 843), (14, 43, -220),
            (14, 45, -122), (14, 49, -1686), (14, 50, -1734), (14, 51, -1670), (14, 52, -2511), (15, 1, -2462),
            (15, 2, -1712), (15, 3, -1719), (15, 4, -1719), (15, 8, -99), (15, 10, -223), (15, 23, 905),
            (15, 25, 778), (15, 29, 1253), (15, 35, 183), (15, 44, -305), (15, 46, -418), (15, 48, -4276),
            (15, 49, -179), (15, 50, -772), (15, 51, -2705), (15, 52, -484), (16, 0, -1397), (16, 1, -2461),
            (16, 3, -1481), (16, 6, -1055), (16, 22, 292), (16, 24, 691), (16, 28, 197), (16, 30, 56),
            (16, 41, -1076), (16, 44, -1331), (16, 45, -61), (16, 46, -705), (16, 47, -2978), (16, 48, -246),
            (16, 49, -1955), (16, 50, -2801), (16, 51, -2208), (16, 52, -730), (17, 1, -174), (17, 2, -1279),
            (17, 4, -708), (17, 5, -644), (17, 15, 1019), (17, 18, 287), (17, 23, 573), (17, 24, 359),
            (17, 25, 1135), (17, 40, -1009), (17, 43, -1071), (17, 44, -2747), (17, 46, -2368), (17, 47, -1015),
            (17, 48, -1654), (17, 49, -2491), (17, 50, -647), (17, 51, -494), (17, 52, -769), (18, 1, -181),
            (18, 4, -495), (18, 16, 744), (18, 17, 66), (18, 20, 100), (18, 23, 487), (18, 24, 702),
            (18, 26, 468), (18, 37, -58), (18, 42, -1472), (18, 43, -1344), (18, 44, -613), (18, 45, -2659),
            (18, 46, -1418), (18, 47, -1194), (18, 48, -1335), (18, 49, -155), (18, 50, -2373), (18, 51, -2919),
            (19, 3, -379), (19, 19, 1493), (19, 22, 496), (19, 23, 825), (19, 36, -208), (19, 38, -76),
            (19, 39, -36), (19, 41, -1763), (19, 42, -1124), (19, 43, -1882), (19, 44, -2597), (19, 45, -2321),
            (19, 47, -613), (19, 48, -1881), (19, 49, -1426), (20, 0, 862), (20, 12, 1672), (20, 14, 487),
            (20, 18, 853), (20, 20, 542), (20, 31, -74), (20, 35, -717), (20, 38, -869), (20, 39, -203),
            (20, 40, -1667), (20, 41, -734), (20, 42, -806), (20, 43, -5410), (20, 45, -100), (20, 46, -3176),
            (20, 47, -387), (20, 48, -2119), (20, 51, -85), (20, 52, -1611), (21, 1, -168), (21, 11, 2073),
            (21, 14, 80), (21, 15, 413), (21, 30, -306), (21, 36, -2040), (21, 37, -1788), (21, 38, -539),
            (21, 39, -2708), (21, 41, -2056), (21, 42, -2503), (21, 44, -1922), (21, 45, -2331), (21, 46, -421),
            (21, 51, -658), (22, 0, 577), (22, 10, 433), (22, 13, 1199), (22, 14, 289), (22, 29, -467),
            (22, 32, -102), (22, 34, -192), (22, 35, -2774), (22, 37, -516), (22, 38, -1803), (22, 39, -884),
            (22, 40, -523), (22, 41, -1509), (22, 42, -1256), (22, 43, -320), (22, 44, -1797), (22, 47, -305),
            (22, 49, -148), (23, 9, 1296), (23, 11, 597), (23, 15, 759), (23, 28, -229), (23, 32, -339),
            (23, 33, -270), (23, 34, -2166), (23, 36, -932), (23, 37, -2765), (23, 38, -1293), (23, 39, -524),
            (23, 40, -3431), (23, 41, -500), (23, 42, -283), (23, 43, -2158), (23, 45, -1125), (23, 46, -257),
            (24, 0, -13), (24, 6, 380), (24, 13, 199), (24, 14, 312), (24, 24, -162), (24, 25, -355),
            (24, 30, -1004), (24, 31, -1290), (24, 32, -1128), (24, 33, -3445), (24, 34, -857), (24, 35, -1369),
            (24, 36, -2675), (24, 39, -3666), (24, 42, -54), (24, 45, -71), (24, 48, -572), (25, 4, 345),
            (25, 7, 1131), (25, 9, 363), (25, 26, -91), (25, 28, -42), (25, 29, -1766), (25, 30, -1315),
            (25, 31, -125), (25, 32, -2423), (25, 33, -460), (25, 34, -1705), (25, 35, -1822), (25, 37, -791),
            (25, 38, -3201), (25, 39, -171), (25, 41, -410), (25, 43, -66), (25, 44, -240), (26, 2, 367),
            (26, 6, 2764), (26, 25, -1558), (26, 28, -3379), (26, 29, -162), (26, 30, -657), (26, 31, -1819),
            (26, 32, -1338), (26, 34, -3102), (26, 35, -555), (26, 36, -1693), (26, 37, -712), (26, 39, -764),
            (26, 40, -150), (26, 51, 191), (27, 3, 206), (27, 5, 1510), (27, 7, 70), (27, 8, 360),
            (27, 21, -586), (27, 24, -2501), (27, 25, -718), (27, 26, -603), (27, 27, -2074), (27, 28, -1225),
            (27, 29, -996), (27, 30, -702), (27, 31, -1356), (27, 32, -2769), (27, 33, -2111), (27, 34, -1189),
            (27, 36, -1496), (27, 39, -123), (28, 4, 558), (28, 17, -183), (28, 19, -357), (28, 23, -647),
            (28, 24, -1837), (28, 25, -286), (28, 26, -1605), (28, 27, -1374), (28, 28, -890), (28, 29, -1608),
            (28, 30, -900), (28, 31, -2008), (28, 32, -3498), (28, 33, -178), (28, 35, -1575), (28, 37, -585),
            (28, 38, -124), (28, 40, -87), (28, 51, 1799),
        ],
    },
    {
        "m": 1198,
        "primes": [19, 109],
        "S": 1000000,
        "l1_sum": 1193909004,
        "nz": [
            (0, 1, 8575), (0, 3, 11728), (0, 7, 7972), (0, 9, 4677), (0, 35, -10088), (0, 38, -8417),
            (0, 40, -6708), (0, 41, -7311), (0, 44, -27045), (0, 45, -5192), (0, 46, -16423), (0, 47, -39157),
            (0, 48, -13227), (0, 49, -1656), (0, 50, -29951), (0, 51, -15177), (0, 52, -9728), (0, 53, -16529),
            (0, 54, -32710), (-1, 0, -490879), (-1, -1, 5061), (-1, 1, 4287), (-1, 3, 5864), (-1, 7, 3986),
            (-1, 9, 2339), (-1, 35, -5044), (-1, 38, -4208), (-1, 40, -3354), (-1, 41, -3655), (-1, 44, -13522),
            (-1, 45, -2596), (-1, 46, -8211), (-1, 47, -19579), (-1, 48, -6613), (-1, 49, -828), (-1, 50, -14975),
            (-1, 51, -7589), (-1, 52, -4864), (-1, 53, -8264), (-1, 54, -16355), (1, 0, 144), (1, -1, 72),
            (3, 0, 702), (3, -1, 351), (8, 0, -2677), (8, -1, -1339), (9, 0, -1447), (9, -1, -723),
        ],
    },
    {
        "m": 1310,
        "primes": [7, 17, 19],
        "S": 1000000,
        "l1_sum": 1274008470,
        "nz": [
            (0, 0, -1, -501500), (0, 1, 0, -51697), (0, 1, -1, -25848), (0, 7, 0, 166911), (0, 7, -1, 83456),
            (0, 9, 0, 22365), (0, 9, -1, 11182), (0, 10, 0, 172005), (0, 10, -1, 86002), (0, 16, 0, -63889),
            (0, 16, -1, -31944), (-1, 0, 0, -501500), (-1, 0, -1, -250750), (-1, 1, 0, -25848), (-1, 1, -1, -12924),
            (-1, 7, 0, 83456), (-1, 7, -1, 41728), (-1, 9, 0, 11182), (-1, 9, -1, 5591), (-1, 10, 0, 86002),
            (-1, 10, -1, 43001), (-1, 16, 0, -31944), (-1, 16, -1, -15972),
        ],
    },
]


def main():
    assert self_ast_audit()
    D = 10**18
    pi_lo, pi_hi = prove_pi_bracket(D)
    print("AST audit: PASS (zero floats, zero true division)")
    print("Machin pi bracket width (scaled by 10^18):", pi_hi - pi_lo)

    all_primes = sorted({p for c in CERTIFICATES for p in c["primes"]})
    specs = {}
    for p in all_primes:
        specs[p] = build_prime_spec_int(p, pi_lo, pi_hi, D)
    print("Verified prime tori & exact orbit counts for primes:", all_primes)

    total_eigs = 0
    total_assertions = 0
    for cert in CERTIFICATES:
        m = cert["m"]
        primes = cert["primes"]
        S = cert["S"]
        nz = cert["nz"]
        X = 1
        eta_X = 1
        for p in primes:
            X *= p
            eta_X *= (1 if p % 3 == 1 else -1)

        assert m >= 4 and m % 2 == 0
        assert (m * m - 1) % X == 0
        total_assertions += 2

        # Verify weighted l1 sum and strict elimination
        seen_q = set()
        l1_calc = 0
        t = len(primes)
        for entry in nz:
            q_tuple = entry[:-1]
            y = entry[-1]
            assert any(q != 0 for q in q_tuple)
            assert q_tuple not in seen_q
            seen_q.add(q_tuple)
            sz = 1
            for idx in range(t):
                sz *= specs[primes[idx]][1][q_tuple[idx]]
            l1_calc += abs(y) * sz
        assert l1_calc == cert["l1_sum"]
        assert l1_calc < m * S
        beats_sqrt3 = (3 * l1_calc * l1_calc < X * X * S * S)
        if X in (1537, 2071, 2261):
            assert beats_sqrt3
        total_assertions += 3

        # Enumerate all V0(X) eigenstates and certify acc_lo >= S * D
        v0_states = []
        def rec(idx, cur, jsum):
            if idx == t:
                if jsum % 3 == 0:
                    v0_states.append(tuple(cur))
                return
            jmods = specs[primes[idx]][0]
            for r in range(len(jmods)):
                rec(idx + 1, cur + [r], jsum + jmods[r])
        rec(0, [], 0)
        expected_dim = (X + 2 * eta_X) // 3
        assert len(v0_states) == expected_dim
        total_assertions += 1

        min_lo = None
        lam_list = [specs[p][2] for p in primes]
        for st in v0_states:
            acc_lo = 0
            for entry in nz:
                y = entry[-1]
                prod_iv = lam_list[0][st[0]][entry[0]]
                for idx in range(1, t):
                    prod_iv = iv_mul_scaled(prod_iv, lam_list[idx][st[idx]][entry[idx]], D)
                term_iv = iv_scale_int(prod_iv, y)
                acc_lo += term_iv[0]
            assert acc_lo >= S * D, f"Failed at X={X}, st={st}: {acc_lo} < {S * D}"
            if min_lo is None or acc_lo < min_lo:
                min_lo = acc_lo
            total_eigs += 1
            total_assertions += 1

        min_eig_1e6 = (min_lo * 10**6) // (S * D)
        lcert_1e6 = (X * S * 10**6) // l1_calc
        tag = "> sqrt(3) [ALL m]" if beats_sqrt3 else "> X/m"
        pstr = "*".join(str(p) for p in primes)
        print(
            f"PASS X={X:4d} ({pstr:9s}), m={m:4d}, dim(V0)={len(v0_states):3d}, "
            f"nnz={len(nz):3d}, l1={l1_calc:10d} < {m*S:10d}, "
            f"min_eig>={min_eig_1e6 // 10**6}.{min_eig_1e6 % 10**6:06d}, "
            f"L_cert={lcert_1e6 // 10**6}.{lcert_1e6 % 10**6:06d} {tag}"
        )

    print(f"ALL 4 MODULI VERIFIED: {total_eigs} exact eigenvalue lower bounds, {total_assertions} core assertions PASS.")


if __name__ == "__main__":
    main()
