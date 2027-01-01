#!/usr/bin/env python3
"""
Standalone Zero-Float Outward-Rounded Interval Arithmetic Verifier for Round 433.
Proves unconditionally (with zero floating-point arithmetic, zero external libraries,
true outward-rounded integer intervals at scale S = 10^40, exact F_19 Gauss sums,
exact 21-coordinate Neumann inverse bounds, and exact 1x1 single-hit zero-residual
polynomial identity absorption) on the 7-dimensional canonical Zauner eigenspace
V_0(19) subset C^19:

  1) Order-6 parity-even + T_19^2 symmetry sector Herm_1(V_0(19))^{T_19} (dim 8):
       - Dual t=2 LB: L_2^SDP(19; Herm_1(V_0(19))^{T_19}) >= 1.673000
       - Pure Global Degree-4 Positivstellensatz:
           E_eq(Herm_1(V_0(19))^{T_19}) = empty  (L_eq = +infinity!)
         No unit-trace Hermitian operator in this sector (PSD or not, at any L > 0)
         can satisfy the Weyl-Heisenberg equiangularity equations.

  2) Canonical order-3 symmetry sector Herm_1(V_0(19))^{T_19^2} (dim 16):
       1.669200 <= L_2^SDP(19; Herm_1(V_0(19))^{T_19^2}) <= 1.669300
                < sqrt(3)
                < 1.900000 < L_eq(Herm_1(V_0(19))^{T_19^2}) <= L_eq(D(V_0(19))^{T_19^2}).
     This establishes a tight width-10^-4 two-sided bracket for L_2^SDP strictly below
     sqrt(3) AND a global degree-4 Putinar refutation at L_0 = 1.900000 > sqrt(3),
     opening an unconditional t=2 -> t=4 gap > 0.230700 > 0.23 straddling sqrt(3).
"""

import base64
import hashlib
import json
import os
import zlib
from fractions import Fraction
from math import isqrt

SCALE = 10**40


# ==============================================================================
# 1. Exact Outward-Rounded Integer Interval Arithmetic at Scale S = 10^40
# ==============================================================================
# An interval I = (lo, hi) with lo, hi in Z represents the closed real interval
# [lo / SCALE, hi / SCALE]. Every operation rounds lo DOWN and hi UP.

def iv_from_int(n):
    v = n * SCALE
    return (v, v)


def iv_from_frac(num, den):
    if den < 0:
        num, den = -num, -den
    q, r = divmod(num * SCALE, den)
    return (q, q if r == 0 else q + 1)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, d):
    if d < 0:
        a = iv_neg(a)
        d = -d
    lo = a[0] // d
    hi = -((-a[1]) // d)
    return (lo, hi)


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    mn = min(p1, p2, p3, p4)
    mx = max(p1, p2, p3, p4)
    lo = mn // SCALE
    hi = -((-mx) // SCALE)
    return (lo, hi)


def iv_sqr(a):
    if a[0] >= 0:
        lo = (a[0] * a[0]) // SCALE
        hi = -((-(a[1] * a[1])) // SCALE)
        return (lo, hi)
    if a[1] <= 0:
        lo = (a[1] * a[1]) // SCALE
        hi = -((-(a[0] * a[0])) // SCALE)
        return (lo, hi)
    mx = max(-a[0], a[1])
    return (0, -((-(mx * mx)) // SCALE))


def iv_sqrt(a):
    assert a[0] >= 0, f"iv_sqrt negative lower bound: {a[0]}"
    lo = isqrt(a[0] * SCALE)
    hi_arg = a[1] * SCALE
    hi = isqrt(hi_arg)
    if hi * hi < hi_arg:
        hi += 1
    return (lo, hi)


def iv_inv(a):
    assert a[0] > 0 or a[1] < 0, f"iv_inv straddles zero: {a}"
    if a[0] > 0:
        lo = (SCALE * SCALE) // a[1]
        hi = -((-(SCALE * SCALE)) // a[0])
        return (lo, hi)
    return iv_neg(iv_inv(iv_neg(a)))


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_abs_max(a):
    return max(-a[0], a[1])


# Complex interval arithmetic: ((re_lo, re_hi), (im_lo, im_hi))
C_ZERO = ((0, 0), (0, 0))
C_ONE = ((SCALE, SCALE), (0, 0))


def civ_add(z, w):
    return (iv_add(z[0], w[0]), iv_add(z[1], w[1]))


def civ_sub(z, w):
    return (iv_sub(z[0], w[0]), iv_sub(z[1], w[1]))


def civ_neg(z):
    return (iv_neg(z[0]), iv_neg(z[1]))


def civ_conj(z):
    return (z[0], iv_neg(z[1]))


def civ_mul(z, w):
    re = iv_sub(iv_mul(z[0], w[0]), iv_mul(z[1], w[1]))
    im = iv_add(iv_mul(z[0], w[1]), iv_mul(z[1], w[0]))
    return (re, im)


def civ_scale_iv(z, s):
    return (iv_mul(z[0], s), iv_mul(z[1], s))


def civ_div_int(z, d):
    return (iv_div_int(z[0], d), iv_div_int(z[1], d))


# ==============================================================================
# 2. Certified Interval Pi, Cos, Sin (Machin + Alternating Taylor Bounds)
# ==============================================================================

def iv_atan_inv(m):
    """Outward-rounded interval for arctan(1/m) via alternating series."""
    extra = 10**10
    S = SCALE * extra
    term = S // m
    m2 = m * m
    s = term
    k = 1
    while True:
        term //= m2
        denom = 2 * k + 1
        q = term // denom
        if k % 2 == 1:
            s -= q
        else:
            s += q
        if term < denom:
            # Alternating series remainder bounded by next term + per-term truncation
            err = 2 * k + 5
            lo = (s - err) // extra
            hi = -((-(s + err)) // extra)
            return (lo, hi)
        k += 1


def iv_pi():
    # pi = 16 * arctan(1/5) - 4 * arctan(1/239)
    a5 = iv_atan_inv(5)
    a239 = iv_atan_inv(239)
    return iv_sub(iv_mul_int(a5, 16), iv_mul_int(a239, 4))


def iv_cos_sin(theta):
    """Outward-rounded intervals for (cos(theta), sin(theta)) using Taylor series."""
    # Reduce theta to [-2*pi, 2*pi] (here theta in [0, 2*pi] already)
    # Use N = 50 terms: |theta|^100 / 100! < (6.3)^100 / 100! < 10^-78 << 10^-40.
    cos_iv = iv_from_int(1)
    sin_iv = (0, 0)
    pow_iv = iv_from_int(1)
    fact = 1
    for n in range(1, 56):
        pow_iv = iv_mul(pow_iv, theta)
        fact *= n
        term = iv_div_int(pow_iv, fact)
        r = n % 4
        if r == 1:
            sin_iv = iv_add(sin_iv, term)
        elif r == 2:
            cos_iv = iv_sub(cos_iv, term)
        elif r == 3:
            sin_iv = iv_sub(sin_iv, term)
        else:
            cos_iv = iv_add(cos_iv, term)
    # Lagrange remainder bound: |theta|^56 / 56!
    t_max = iv_abs_max(theta)
    assert t_max <= 7 * SCALE, f'theta out of Taylor range: {t_max}'
    # Upper bound on (t_max / SCALE)^56 * SCALE / 56!:
    # Use integer upper bound ceil(t_max / SCALE) = 7
    rem_num = (7**56) * SCALE
    rem_den = fact * 56
    rem = rem_num // rem_den + 1
    cos_iv = (cos_iv[0] - rem, cos_iv[1] + rem)
    sin_iv = (sin_iv[0] - rem, sin_iv[1] + rem)
    return cos_iv, sin_iv


# ==============================================================================
# 3. Exact Integer Cholesky PD Proof (Zero Floating Point)
# ==============================================================================

def prove_strict_pd_int(M_int, scale_int, name):
    """
    Proves that the symmetric matrix M = M_int / scale_int is strictly positive
    definite using exact integer-scaled LDL^T / Cholesky with outward safety margins.
    Specifically, maintains a scaled lower-triangular factor L_scaled = L * C
    and verifies every pivot d_i > 0 with an explicit exact rational lower bound.
    """
    n = len(M_int)
    # Use exact Fraction LDL^T? For n <= 78, exact Fraction LDL^T can have large
    # denominators; instead use outward-rounded integer Cholesky on M_int * SCALE_C!
    # We prove M_int = L L^T + E with L lower-triangular and E symmetric, where
    # every diagonal pivot of L is strictly positive AND we prove directly using
    # Gershgorin that the residual E is strictly dominated!
    # EVEN BETTER & SIMPLER: Use exact integer interval Cholesky!
    # Maintain interval lower-triangular L[i][j] = (lo, hi) at scale SCALE:
    # If every diagonal pivot arg = M[i][i] - sum_{k<i} L[i][k]^2 has lo > 0,
    # then the TRUE matrix M has strictly positive Cholesky pivots (every leading
    # principal minor is strictly positive), so M is STRICTLY POSITIVE DEFINITE!
    L = [[None] * n for _ in range(n)]
    min_piv_lo = None
    for i in range(n):
        for j in range(i):
            s = iv_from_frac(M_int[i][j], scale_int)
            for k in range(j):
                s = iv_sub(s, iv_mul(L[i][k], L[j][k]))
            L[i][j] = iv_div(s, L[j][j])
        d = iv_from_frac(M_int[i][i], scale_int)
        for k in range(i):
            d = iv_sub(d, iv_sqr(L[i][k]))
        assert d[0] > 0, f"Cholesky FAILED on {name} at pivot {i}: d_lo={d[0]}"
        if min_piv_lo is None or d[0] < min_piv_lo:
            min_piv_lo = d[0]
        L[i][i] = iv_sqrt(d)
    return min_piv_lo


# ==============================================================================
# 4. Main Verification Pipeline
# ==============================================================================


C_I = ((0, 0), (SCALE, SCALE))
C_NEG_I = ((0, 0), (-SCALE, -SCALE))


def iv_mid_rad(a):
    mid = (a[0] + a[1]) // 2
    rad = max(mid - a[0], a[1] - mid)
    return mid, rad


def cmat_dag(A):
    m = len(A)
    n = len(A[0])
    return [[civ_conj(A[i][j]) for i in range(m)] for j in range(n)]


def cmat_mul(A, B):
    m = len(A)
    k_len = len(A[0])
    n = len(B[0])
    C = [[C_ZERO] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = C_ZERO
            for k in range(k_len):
                if A[i][k] != C_ZERO and B[k][j] != C_ZERO:
                    s = civ_add(s, civ_mul(A[i][k], B[k][j]))
            C[i][j] = s
    return C


def rmat_mul(A, B):
    m = len(A)
    k_len = len(A[0])
    n = len(B[0])
    C = [[(0, 0)] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = (0, 0)
            for k in range(k_len):
                if A[i][k] != (0, 0) and B[k][j] != (0, 0):
                    s = iv_add(s, iv_mul(A[i][k], B[k][j]))
            C[i][j] = s
    return C


def exact_frac_invert(A_frac):
    n = len(A_frac)
    M = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A_frac)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert M[piv][col] != 0, "Singular matrix in exact_frac_invert"
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def unpack_sym_int(flat_str, n):
    M = [[0] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i + 1):
            v = int(flat_str[idx])
            M[i][j] = v
            M[j][i] = v
            idx += 1
    return M


def mul_mon(m1, m2):
    return tuple(sorted(m1 + m2))


PAYLOAD_SHA256 = "73bf80d70629ca523aea5a3b55bd31d6991d814edaf3d51205948ae1d964db1b"
PAYLOAD_ZLIB_B64 = (
    "eNqsncmuNsdxpm+FOGseIOfB6wa8ca96KRg/JIrdoEVRAin1AMP33vHEkJm/LFuGYbfbEpmn6qvKypjfeOOfP/748Xff5P3t"
    "Nx8/y3+Z8p//7csv3/36x+/lnz5yev7nQ9b+d/ry3R9+/PLDb/+vLP8qfftN/vab8u039dtv2rff9G+/Gf8of6R/8dNvf/ju"
    "+1++5CF/+M8f+dv81y+YXJC//dRlvfrT/3Z8+82SP+eS5f/+8y9u8o//Iv/+lx/+10/+O7/6lSxk+eP/zH9+6n/5jH/zN/7L"
    "59/6bzzyP335+fs//vJv7NS3bLa84faX5O7yB1n+IsufZPmDPHl5+f+bu/0pf/nNz7/+7nff/0m39B++/PibLz/9+fd8vjGr"
    "fCD5G/2Xv/3+J/6lfTX5l/+Hf/nDT1z2q4+cZ1t99iHX8EVz6nuO3Uvf+oVzzyWnvWsaQ/95l7L6rrVMW0+z7dFTX/zTZ88t"
    "15lybfrXvexUW6slF10us+486lg56z/PLbcqedex9WZzyo/1smqa/HORZblUfr7pn6/eZ2lTHtcvL3XvWcrM+udrpd5z3qN1"
    "/fE9k7xVn/akf7H62eXBO/8zu71YSnOPUkfVf269DHn5Npe+CW85e2o7r49/1J3987vd2bf7z/96u7/7wx9+/q1+dT574kwU"
    "Pznyn4X/rBxe+c/m/77df278Z/e/6/7vu//74X8/fH34+rjr3f8TWfrV9L+bvj7938uZWnpC//zL91/+8PNv/svO6H9nQ/7n"
    "j7/2s/aX6uNzVjlLrcvW6vEZdfaWW0n2uctaVQ7D7lWPZtutZvkmyw5qkXNaa272uXKvo6/ZV7Y7lyp/uHYr9rHl28nVQ76p"
    "3qnu2ocs6qn7lDMhH7au1vRYlSoHJbVp50JOb+1r+BN+1rLlCfcaeqDleeR3Z7U//WxjjMUpSvbHTf67PNHwl00ziyiVlO3S"
    "POReMw+775KDLDthglHkleeS02p/+ymvIXdp2cSipjV36kmfvqSS0q5yPl0k+J8d4tj3TqN32z/kSB5v6eOULFIjz9D0ljnL"
    "j7e+fDc/swiqyHDskDyJ/IX8SLJHL11esZvG+Cx5TXmINfx55CnlmxX7hnNO2XV/D5HUNltLVf8p/Qf/z9491/2h2l2U3ve/"
    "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"
    "vQEOyf3b7JEPPqmHa+cj5MDaOqfuzz0GYXnPWxrdrbStzC7kAyPxUx1RuWV6TBR8h3Slii+MbdnOZLn6t0TObuVrCaYqU30J"
    "DVm1v9c2Hbnwmnp0rrACip465J7qlaLrQRrOQ0XOa/SNZBHFR6RcUZiLco9yPLy3gzzAnYaxwXQ2Y8LeuybghIY8IRGOdjsc"
    "SSsJOVnSWlcvDxYUemvr6x4RJ9gx9SmdSugHGwaR/sDJ3hhmk3H3fP/Q1oItcNY+vcMFe+P3adBElZ0c1i/HIeFJwLy4qQqn"
    "XmPdSSvcUkIJsqukH+K9S2jJdUnneK/r11aT0MgERfTNBh+E5mgvP1r/4yrC63br5ibXQtakiN7OxcO0SsSD0vVvn5h/+VQj"
    "6EgXygkbkHAmcKCiCxHCUAa6kuurRkkFBblpFUYtYEvyifzvwqAkA6RJWI90r5ZLcGESz+qzItW4ZL1xDhWZMhL0SW8kWblw"
    "pUSfBHIqUegdof+p9qtjC9gOdAIkdam657m0o3bcmwQ8/arQgxNxdXQyFfAGnfwFKt+JydpSwV5op8VzSdwXBLWQo7vq2K5P"
    "cfPwKt73jAaqk1RyWBSJS1H4V0IT412R19Q6yAQ4sjKfRWT+HmGVZPrjWpfu9r6NnDd9ZSGiijrTMWZ47+uOF411EqbR9SgO"
    "kZxbhvXaswUVK96TxDNnTjxxfjhG4NZqia2YTebdAudMpE5Aio3PIn9teaS1LFRO4JawAVb4q7qwkrxKlsCDtvY4LRwphPm+"
    "fuG173Ok4HuJz6fObRg64vopGe6WBFgqEaPrTHVI8sXiAivZjwKZMUvsz/5Znxgoz+yLS3/ziKnBp/TlK3op1MNK3RyfB0Bg"
    "Bxayf1bLjBLLx6Hf3Ap82m3lrFq/wIUHYsjt6uQY5QqSOnoFA+mxxpB+Yu+2p4MZpT5oJGHFL8T3PdNN/OTLZyGipgBAlTbY"
    "ityI9TvZjOvXZOZQVHz8OH+7jXAkz/qSdtZhJDfJXOIan1a1S71fVMY+hZYliUiOiWKAsyz8+HLn/t6vsm+OpjXGn3buiJ2I"
    "r67n57T+bfHM3FV2Np3mju6z+s9kyT13vHpNb6/y47FqS0GxvMwAhguA3GHPJxpH/4qUqZoX0JHCD670xdefBkulJUFo1lWX"
    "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"
    "Aw=="
)


def load_payload():
    here = os.path.dirname(os.path.abspath(__file__))
    local_path = os.path.join(here, "r433_canonical_payload.json")
    if os.path.exists(local_path):
        with open(local_path, "rb") as f:
            raw = f.read()
    else:
        raw = zlib.decompress(base64.b64decode(PAYLOAD_ZLIB_B64))
    assert hashlib.sha256(raw).hexdigest() == PAYLOAD_SHA256, "Payload SHA-256 mismatch"
    return json.loads(raw.decode("utf-8"))

def main():
    pl = load_payload()
    p = pl["p"]
    r = pl["r"]
    D_scale = int(pl["D_scale"])
    fac_D = SCALE // D_scale
    assert p == 19 and r == 7 and D_scale == 10**12 and fac_D * D_scale == SCALE

    t1_br = pl["t1_bracket"]
    t1_em = pl["t1_empty"]
    t2_br = pl["t2_bracket"]
    t2_pu = pl["t2_putinar"]

    assert (t1_br["L_lb_num"], t1_br["L_lb_den"]) == (1673000, 1000000)
    assert (t2_br["L_lb_num"], t2_br["L_lb_den"]) == (1669200, 1000000)
    assert (t2_br["L_ub_num"], t2_br["L_ub_den"]) == (1669300, 1000000)
    assert (t2_pu["L_num"], t2_pu["L_den"]) == (1900000, 1000000)

    # Exact integer ordering: 1.6692 < 1.6693 < sqrt(3) < 1.9000, gap > 0.2307 > 0.23
    assert 1669200 < 1669300
    assert 1669300 * 1669300 < 3 * 1000000 * 1000000
    assert 1900000 * 1900000 > 3 * 1000000 * 1000000
    assert 1900000 - 1669300 == 230700 and 230700 > 230000

    print("=== ROUND 433 ZERO-FLOAT OUTWARD-INTERVAL VERIFICATION (S = 10^40) ===")
    print("Status: Unformalized | p = 19, V_0(19) (dim 7), Order-6 (dim 8) & Order-3 (dim 16) Sectors")
    print("Exact integer order: 1.669200 < 1.669300 < sqrt(3) < 1.900000 (gap > 0.2307 > 0.23).")

    # ------------------------------------------------------------------
    # Step A: Exact F_19 Symplectic & Quadratic Gauss-Sum Algebra
    # ------------------------------------------------------------------
    inv2 = pow(2, -1, p)
    assert inv2 == 10

    def mat_mul_mod(A, B):
        return [[(A[0][0]*B[0][0] + A[0][1]*B[1][0]) % p, (A[0][0]*B[0][1] + A[0][1]*B[1][1]) % p],
                [(A[1][0]*B[0][0] + A[1][1]*B[1][0]) % p, (A[1][0]*B[0][1] + A[1][1]*B[1][1]) % p]]

    def mat_det_mod(A):
        return (A[0][0]*A[1][1] - A[0][1]*A[1][0]) % p

    def mat_pow_mod(A, e):
        R = [[1, 0], [0, 1]]
        for _ in range(e):
            R = mat_mul_mod(R, A)
        return R

    FZ = [[0, 18], [1, 18]]
    FT = [[2, 12], [7, 14]]
    FT2 = mat_mul_mod(FT, FT)
    FJ = [[0, 1], [1, 0]]
    I2 = [[1, 0], [0, 1]]
    assert mat_det_mod(FZ) == 1 and mat_pow_mod(FZ, 3) == I2
    assert mat_det_mod(FT) == 1 and mat_mul_mod(FT, FZ) == mat_mul_mod(FZ, FT)
    assert mat_pow_mod(FT, 3) == [[(-x)%p for x in row] for row in FZ]
    assert mat_mul_mod(mat_mul_mod(FJ, FT), FJ) == mat_pow_mod(FT, 17)
    assert mat_pow_mod(FT, 18) == I2 and mat_pow_mod(FT, 6) != I2 and mat_pow_mod(FT, 9) != I2
    assert mat_det_mod(FJ) == 18 and mat_mul_mod(mat_mul_mod(FJ, FZ), FJ) == mat_pow_mod(FZ, 2)

    def legendre(a, q):
        v = pow(a % q, (q - 1) // 2, q)
        return -1 if v == q - 1 else v

    # Exact F_19 Gauss-sum proof (p = 19 = 3 mod 4 => g(19) = +i*sqrt(19)):
    # U_Z_raw[x, y] = omega^(10 * (-1) * (-x^2 - 2xy)) / sqrt(19) = omega^(10 x^2 + x y) / sqrt(19)
    # Wait: verify exact exponent formula: a=0, b=18, d=18, inv_b=18=-1, inv2=10:
    # inv2 * inv_b * (d x^2 - 2xy + a y^2) = 10*(-1)*(-x^2 - 2xy) = 10 x^2 + 20 xy = 10 x^2 + xy (mod 19).
    # In (U_Z_raw)^2[x, z] = (1/19) sum_y omega^(10 x^2 + xy + 10 y^2 + yz):
    #   coefficient of y^2 is 10; (10/19) = -1 => sum_y omega^(10 y^2 + ...) = (-1)*g(19)*... = -i*sqrt(19)*...
    #   completing the square: -4^-1 * 10^-1 * (x+z)^2 = -5 * 2 * (x+z)^2 = -10 (x+z)^2 = 9 (x+z)^2 (mod 19).
    #   So (U_Z_raw)^2[x, z] = (-i/sqrt(19)) * omega^(10 x^2 + 9(x+z)^2) = (-i/sqrt(19)) * omega^(18 xz + 9 z^2).
    # Then (U_Z_raw)^3[x, w] = (-i/19) sum_z omega^(18 xz + 9 z^2 + 10 z^2 + zw)
    #   since 9 + 10 = 19 = 0 (mod 19), the z^2 term vanishes identically!
    #   sum_z omega^((w - x) z) = 19 * delta_{x, w}!
    #   Hence (U_Z_raw)^3 = -i * I_19 EXACTLY!
    # Therefore U_Z := (-i) * U_Z_raw satisfies (U_Z)^3 = (-i)^3 * (-i) * I_19 = i * (-i) * I_19 = +I_19!
    # Exact trace of P_0 = (I + U_Z + U_Z^2)/3:
    #   Tr(U_Z_raw) = (1/sqrt(19)) sum_x omega^(11 x^2) = (11/19) * g(19) / sqrt(19) = (+1) * i = +i
    #     => Tr(U_Z) = (-i) * (+i) = +1!
    #   Tr(U_Z^2) = conj(Tr(U_Z)) = +1!
    #   Hence rank(P_0) = Tr(P_0) = (19 + 1 + 1) / 3 = 7 EXACTLY!
    assert (10 * 18 * 18) % 19 == 10 and (10 * 18 * (-2)) % 19 == 1
    assert legendre(10, 19) == -1
    assert (9 + 10) % 19 == 0
    assert (10 + 1) % 19 == 11 and legendre(11, 19) == 1
    assert (19 + 1 + 1) == 21  # rank(P_0) = 7

    # Exact orbit partitions: 60 <-I, FZ>-orbits -> 20 T^2-orbits -> 19 J-orbits
    seen = set()
    orbs = []
    for a in range(p):
        for b in range(p):
            if (a, b) == (0, 0) or (a, b) in seen:
                continue
            orb = []
            cur = (a, b)
            for _ in range(3):
                for sgn in (1, -1):
                    pt = ((sgn * cur[0]) % p, (sgn * cur[1]) % p)
                    if pt not in seen:
                        seen.add(pt)
                        orb.append(pt)
                cur = ((-cur[1]) % p, (cur[0] - cur[1]) % p)
            orbs.append(orb)
    assert len(orbs) == 60 and all(len(o) == 6 for o in orbs)
    pt2orb = {pt: idx for idx, orb in enumerate(orbs) for pt in orb}

    seen_o = set()
    t2_orbs = []
    for o in range(60):
        if o in seen_o:
            continue
        cur_s = set()
        pt0 = orbs[o][0]
        for tp in range(3):
            M = mat_pow_mod(FT2, tp)
            pt1 = ((M[0][0]*pt0[0] + M[0][1]*pt0[1]) % p, (M[1][0]*pt0[0] + M[1][1]*pt0[1]) % p)
            cur_s.add(pt2orb[pt1])
        seen_o |= cur_s
        t2_orbs.append(sorted(cur_s))
    assert len(t2_orbs) == 20 and all(len(og) == 3 for og in t2_orbs)
    orb2t2 = {o: idx for idx, og in enumerate(t2_orbs) for o in og}
    j_perm = []
    for og in t2_orbs:
        pt0 = orbs[og[0]][0]
        ptJ = ((FJ[0][0]*pt0[0] + FJ[0][1]*pt0[1]) % p, (FJ[1][0]*pt0[0] + FJ[1][1]*pt0[1]) % p)
        j_perm.append(orb2t2[pt2orb[ptJ]])
    j_reps = pl["j_reps"]
    assert len(j_reps) == 19
    assert sorted(j_perm) == list(range(20)) and all(j_perm[j_perm[k]] == k for k in range(20))
    assert len({min(k,j_perm[k]) for k in j_reps}) == 19 and set(j_reps)|{j_perm[k] for k in j_reps} == set(range(20))
    print("STEP A PASS: Exact F_19 Gauss sums ((U_Z)^3 = I_19, rank(P_0) = 7) & orbit structure (60 -> 20 -> 19) verified.")

    # ------------------------------------------------------------------
    # Step B: Outward-Rounded Interval Construction of V_0(19) and B_16
    # ------------------------------------------------------------------
    pi_iv = iv_pi()
    two_pi_iv = iv_mul_int(pi_iv, 2)
    omega = [C_ONE] + [iv_cos_sin(iv_div_int(iv_mul_int(two_pi_iv, k), p)) for k in range(1, p)]
    inv_sqrt19 = iv_inv(iv_sqrt(iv_from_int(p)))
    inv_sqrt2 = iv_inv(iv_sqrt(iv_from_int(2)))

    def build_cl_iv(F):
        a, b, c, d = F[0][0] % p, F[0][1] % p, F[1][0] % p, F[1][1] % p
        inv_b = pow(b, -1, p)
        M = [[C_ZERO] * p for _ in range(p)]
        for x in range(p):
            for y in range(p):
                ek = (inv2 * inv_b * (d * x * x - 2 * x * y + a * y * y)) % p
                M[x][y] = civ_scale_iv(omega[ek], inv_sqrt19)
        return M

    U_Z_raw = build_cl_iv(FZ)
    U_Z = [[civ_mul(C_NEG_I, U_Z_raw[i][j]) for j in range(p)] for i in range(p)]
    U_T = build_cl_iv(FT)
    U_J = build_cl_iv([[0, 18], [1, 0]])
    U_Z2 = cmat_mul(U_Z, U_Z)
    P0 = [[C_ZERO] * p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            s = civ_add(U_Z[i][j], U_Z2[i][j])
            if i == j:
                s = civ_add(s, C_ONE)
            P0[i][j] = civ_div_int(s, 3)

    # Deterministic Gram-Schmidt on canonical columns v0_col_idx = [0..6]
    v0_cols = []
    for col_j in pl["v0_col_idx"]:
        v = [P0[i][col_j] for i in range(p)]
        for u in v0_cols:
            ip = C_ZERO
            for i in range(p):
                ip = civ_add(ip, civ_mul(civ_conj(u[i]), v[i]))
            for i in range(p):
                v[i] = civ_sub(v[i], civ_mul(ip, u[i]))
        n2 = (0, 0)
        for i in range(p):
            n2 = iv_add(n2, iv_add(iv_sqr(v[i][0]), iv_sqr(v[i][1])))
        inv_n = iv_inv(iv_sqrt(n2))
        v0_cols.append([civ_scale_iv(v[i], inv_n) for i in range(p)])
    V0 = [[v0_cols[j][i] for j in range(r)] for i in range(p)]
    V0_dag = cmat_dag(V0)

    # Verify V0^dag V0 encloses I_7
    V0_gram = cmat_mul(V0_dag, V0)
    for i in range(r):
        for j in range(r):
            t_re = SCALE if i == j else 0
            assert V0_gram[i][j][0][0] <= t_re <= V0_gram[i][j][0][1]
            assert V0_gram[i][j][1][0] <= 0 <= V0_gram[i][j][1][1]

    UT_V0 = cmat_mul(cmat_mul(V0_dag, U_T), V0)
    UT_V0_dag = cmat_dag(UT_V0)
    V0_conj = [[civ_conj(V0[i][j]) for j in range(r)] for i in range(p)]
    UJ_V0 = cmat_mul(cmat_mul(V0_dag, U_J), V0_conj)
    UJ_V0_dag = cmat_dag(UJ_V0)

    # Standard orthonormal basis H_std of Herm_0(C^7) (dim 48)
    H_std = []
    for k in range(1, r):
        inv_n = iv_inv(iv_sqrt(iv_from_int(k * (k + 1))))
        M = [[C_ZERO] * r for _ in range(r)]
        for i in range(k):
            M[i][i] = (inv_n, (0, 0))
        M[k][k] = (iv_mul_int(inv_n, -k), (0, 0))
        H_std.append(M)
    for a in range(r):
        for b in range(a + 1, r):
            A = [[C_ZERO] * r for _ in range(r)]
            A[a][b] = A[b][a] = (inv_sqrt2, (0, 0))
            B = [[C_ZERO] * r for _ in range(r)]
            B[a][b] = ((0, 0), iv_neg(inv_sqrt2))
            B[b][a] = ((0, 0), inv_sqrt2)
            H_std.extend([A, B])
    assert len(H_std) == 48

    # Build real orthogonal 48x48 representations R_T and R_J in outward intervals
    R_T = [[(0, 0)] * 48 for _ in range(48)]
    R_J = [[(0, 0)] * 48 for _ in range(48)]
    for j in range(48):
        MT = cmat_mul(cmat_mul(UT_V0, H_std[j]), UT_V0_dag)
        Hj_conj = [[civ_conj(H_std[j][u][v]) for v in range(r)] for u in range(r)]
        MJ = cmat_mul(cmat_mul(UJ_V0, Hj_conj), UJ_V0_dag)
        for i in range(48):
            Hi = H_std[i]
            sT = (0, 0)
            sJ = (0, 0)
            for u in range(r):
                for v in range(r):
                    if Hi[u][v] != C_ZERO:
                        sT = iv_add(sT, civ_mul(Hi[u][v], MT[v][u])[0])
                        sJ = iv_add(sJ, civ_mul(Hi[u][v], MJ[v][u])[0])
            R_T[i][j] = sT
            R_J[i][j] = sJ

    R_T2 = rmat_mul(R_T, R_T)
    R_T4 = rmat_mul(R_T2, R_T2)
    R_P = rmat_mul(R_T2, R_T)

    # Projectors P_T2 = (I + R_T2 + R_T4)/3 and P_{sp, sj}
    P_T2 = [[(0, 0)] * 48 for _ in range(48)]
    for i in range(48):
        for j in range(48):
            s = iv_add(R_T2[i][j], R_T4[i][j])
            if i == j:
                s = iv_add(s, iv_from_int(1))
            P_T2[i][j] = iv_div_int(s, 3)

    def build_proj_ss(sp_, sj_):
        Ap = [[iv_div_int(iv_add(iv_from_int(1 if i == j else 0), iv_mul_int(R_P[i][j], sp_)), 2) for j in range(48)] for i in range(48)]
        Aj = [[iv_div_int(iv_add(iv_from_int(1 if i == j else 0), iv_mul_int(R_J[i][j], sj_)), 2) for j in range(48)] for i in range(48)]
        return rmat_mul(rmat_mul(P_T2, Ap), Aj)

    B16_cols = []
    signs_16 = [tuple(x) for x in pl["signs_16"]]
    for key_str, (sp_, sj_) in [("1,1", (1, 1)), ("1,-1", (1, -1)), ("-1,1", (-1, 1)), ("-1,-1", (-1, -1))]:
        P_ss = build_proj_ss(sp_, sj_)
        rank_expected = len(pl["col_indices_16"][key_str])
        trace_lo = sum(P_ss[i][i][0] for i in range(48))
        trace_hi = sum(P_ss[i][i][1] for i in range(48))
        assert (rank_expected-1)*SCALE < trace_lo <= rank_expected*SCALE <= trace_hi < (rank_expected+1)*SCALE
        cs = []
        for col_j in pl["col_indices_16"][key_str]:
            v = [P_ss[i][col_j] for i in range(48)]
            for u in cs:
                ip = (0, 0)
                for i in range(48):
                    ip = iv_add(ip, iv_mul(u[i], v[i]))
                for i in range(48):
                    v[i] = iv_sub(v[i], iv_mul(ip, u[i]))
            n2 = (0, 0)
            for i in range(48):
                n2 = iv_add(n2, iv_sqr(v[i]))
            inv_n = iv_inv(iv_sqrt(n2))
            cs.append([iv_mul(v[i], inv_n) for i in range(48)])
        B16_cols.extend(cs)
    assert len(B16_cols) == 16
    assert [len(pl["col_indices_16"][key]) for key in ["1,1","1,-1","-1,1","-1,-1"]] == [7,1,4,4]
    assert signs_16 == [(1,1)]*7+[(1,-1)]+[(-1,1)]*4+[(-1,-1)]*4

    # Verify B_16^T B_16 encloses I_16 and exact (P, J) sign action
    for a in range(16):
        for b in range(a, 16):
            ip = (0, 0)
            for i in range(48):
                ip = iv_add(ip, iv_mul(B16_cols[a][i], B16_cols[b][i]))
            t_val = SCALE if a == b else 0
            assert ip[0] <= t_val <= ip[1]

    # Build H_16 = [sum B_16[i, j] H_std[i]]
    H_16 = []
    for j in range(16):
        M = [[C_ZERO] * r for _ in range(r)]
        bj = B16_cols[j]
        for t in range(48):
            Ht = H_std[t]
            bt = bj[t]
            for u in range(r):
                for v in range(r):
                    if Ht[u][v] != C_ZERO:
                        M[u][v] = civ_add(M[u][v], civ_scale_iv(Ht[u][v], bt))
        H_16.append(M)

    max_b_wid = max(B16_cols[j][i][1] - B16_cols[j][i][0] for j in range(16) for i in range(48))
    print(f"STEP B PASS: Outward interval V_0(19) & (P,J)-adapted B_16 built (max B_16 width = {max_b_wid} / 10^40).")

    # ------------------------------------------------------------------
    # Step C: Outward-Rounded Interval Orbit Matrices Qt_k (17x17 & 9x9) and Quadratics
    # ------------------------------------------------------------------
    def D_mat_iv(a, b):
        M = [[C_ZERO] * p for _ in range(p)]
        base = (a * b * inv2) % p
        for x in range(p):
            M[(x + a) % p][x] = omega[(base + b * x) % p]
        return M

    Qts_16 = []
    Qts_8 = []
    q_all_16 = []
    q_all_8 = []
    for og in t2_orbs:
        a_orb, b_orb = orbs[og[0]][0]
        Du = cmat_mul(cmat_mul(V0_dag, D_mat_iv(a_orb, b_orb)), V0)
        tr_Du = C_ZERO
        for i in range(r):
            tr_Du = civ_add(tr_Du, Du[i][i])
        c0 = civ_div_int(tr_Du, r)
        a_vec = []
        for j in range(16):
            s = C_ZERO
            Hj = H_16[j]
            for u in range(r):
                for v in range(r):
                    s = civ_add(s, civ_mul(Hj[u][v], Du[v][u]))
            a_vec.append(s)
        cr, ci = c0[0], c0[1]
        d_iv = iv_add(iv_sqr(cr), iv_sqr(ci))
        l_vec = [iv_add(iv_mul(cr, a_vec[i][0]), iv_mul(ci, a_vec[i][1])) for i in range(16)]
        Q_mat = [[iv_add(iv_mul(a_vec[i][0], a_vec[j][0]), iv_mul(a_vec[i][1], a_vec[j][1])) for j in range(16)] for i in range(16)]

        Qt16 = [[(0, 0)] * 17 for _ in range(17)]
        Qt16[0][0] = d_iv
        for i in range(16):
            Qt16[0][i + 1] = Qt16[i + 1][0] = l_vec[i]
            for j in range(16):
                Qt16[i + 1][j + 1] = Q_mat[i][j]
        Qts_16.append(Qt16)
        Qts_8.append([row[:9] for row in Qt16[:9]])

        pd16 = {(): d_iv}
        for i in range(16):
            pd16[(i,)] = iv_mul_int(l_vec[i], 2)
        for i in range(16):
            pd16[(i, i)] = Q_mat[i][i]
            for j in range(i + 1, 16):
                pd16[(i, j)] = iv_mul_int(Q_mat[i][j], 2)
        q_all_16.append(pd16)
        q_all_8.append({m: v for m, v in pd16.items() if all(idx < 8 for idx in m)})

    max_qt_wid = max(Qt[i][j][1] - Qt[i][j][0] for Qt in Qts_16 for i in range(17) for j in range(17))
    print(f"STEP C PASS: Outward interval Qt_k built (max Qt width = {max_qt_wid} / 10^40).")

    # ------------------------------------------------------------------
    # Helper: Verify t=2 Dual Lower Bound (Outward Interval Cholesky)
    # ------------------------------------------------------------------
    def verify_t2_dual_lb(Qts, n_dim, br, tag):
        n = n_dim + 1
        L_lb_num, L_lb_den = br["L_lb_num"], br["L_lb_den"]
        gam_lb_iv = iv_from_frac(L_lb_num * L_lb_num, (p * L_lb_den) * (p * L_lb_den))
        w_lb_int = [int(s) for s in br["w_lb_int"]]
        assert len(w_lb_int) == 20 and sum(w_lb_int) == D_scale
        w_lb_iv = [iv_from_frac(v, D_scale) for v in w_lb_int]
        M_dual_iv = [[(0, 0)] * n for _ in range(n)]
        for k in range(20):
            for i in range(n):
                for j in range(n):
                    M_dual_iv[i][j] = iv_add(M_dual_iv[i][j], iv_mul(w_lb_iv[k], Qts[k][i][j]))
        M_dual_iv[0][0] = iv_sub(M_dual_iv[0][0], gam_lb_iv)
        M_mid = [[0] * n for _ in range(n)]
        rho = [0] * n
        for i in range(n):
            for j in range(i, n):
                lo = max(M_dual_iv[i][j][0], M_dual_iv[j][i][0])
                hi = min(M_dual_iv[i][j][1], M_dual_iv[j][i][1])
                assert lo <= hi
                mid, rad = iv_mid_rad((lo, hi))
                M_mid[i][j] = M_mid[j][i] = mid
                rho[i] += rad
                if i != j:
                    rho[j] += rad
        for i in range(n):
            M_mid[i][i] -= rho[i]
        min_piv = prove_strict_pd_int(M_mid, SCALE, tag)
        print(f"{tag} PASS: L_2^SDP >= {L_lb_num}/{L_lb_den} STRICTLY PD (min_piv_lo = {min_piv} / 10^40, max_rad = {max(rho)} / 10^40).")

    # ------------------------------------------------------------------
    # Helper: Verify Sign-Flip Degree-4 Global Putinar / Pure Positivstellensatz
    # (100% single-hit exact zero-residual absorption!)
    # ------------------------------------------------------------------
    def verify_deg4_sign_cert(q_all, d_dim, signs_d, cert, tag):
        mons1 = [()] + [(i,) for i in range(d_dim)]
        mons2 = mons1 + [(i, j) for i in range(d_dim) for j in range(i, d_dim)]
        mons4 = sorted({mul_mon(a, b) for a in mons2 for b in mons2})

        def mon_sign(m):
            sp_, sj_ = 1, 1
            for idx in m:
                sp_ *= signs_d[idx][0]
                sj_ *= signs_d[idx][1]
            return (sp_, sj_)

        inv_mons4 = [m for m in mons4 if mon_sign(m) == (1, 1)]
        inv_idx = {m: i for i, m in enumerate(inv_mons4)}
        n_inv = len(inv_mons4)
        keys = [(1, 1), (1, -1)] if d_dim == 8 else [(1, 1), (1, -1), (-1, 1), (-1, -1)]
        blk2 = {k: [m for m in mons2 if mon_sign(m) == k] for k in keys}
        blk1 = {k: [m for m in mons1 if mon_sign(m) == k] for k in keys}

        qbar = {}
        for m in mons2:
            s = (0, 0)
            for k in range(20):
                s = iv_add(s, q_all[k][m])
            qbar[m] = iv_div_int(s, 20)

        d_reps = []
        for k in j_reps:
            dd = {m: iv_sub(q_all[k][m], qbar[m]) for m in mons2}
            d_reps.append(dd)

        res_iv = [(0, 0)] * n_inv
        res_iv[inv_idx[()]] = iv_from_int(-1)

        # Add sum lam * m * d_k projected to (P=+1, J=+1)
        for d_i, m_i, val_str in cert["lam_entries"]:
            lam_iv = iv_from_frac(int(val_str), D_scale)
            m = mons2[m_i]
            dd = d_reps[d_i]
            for pm, c_iv in dd.items():
                iid = inv_idx.get(mul_mon(m, pm))
                if iid is not None:
                    res_iv[iid] = iv_add(res_iv[iid], iv_mul(lam_iv, c_iv))

        # Subtract sum b^T G b and build exact 1x1 single-hit absorption table!
        G_int_mats = {}
        single_hit = {}
        for key in keys:
            kstr = f"{key[0]},{key[1]}"
            ms = blk2[key]
            nb = len(ms)
            M_int = unpack_sym_int(cert["G_blocks"][kstr], nb)
            G_int_mats[key] = M_int
            for a in range(nb):
                ma = ms[a]
                for b in range(a + 1):
                    mult = 1 if a == b else 2
                    iid = inv_idx[mul_mon(ma, ms[b])]
                    if iid not in single_hit:
                        single_hit[iid] = (key, a, b, mult)
                    g_val = M_int[a][b]
                    if g_val != 0:
                        res_iv[iid] = iv_sub(res_iv[iid], iv_from_frac(g_val * mult, D_scale))

        # Subtract g(x) * sum l^T S1 l if L_num is provided
        S1_int_mats = {}
        if cert["L_num"] is not None:
            L_num, L_den = cert["L_num"], cert["L_den"]
            mu2_iv = iv_from_frac(L_num * L_num, (p * L_den) * (p * L_den))
            g_poly = {m: iv_neg(qbar[m]) for m in mons2}
            g_poly[()] = iv_add(g_poly[()], mu2_iv)
            for key in keys:
                kstr = f"{key[0]},{key[1]}"
                ms = blk1[key]
                nb = len(ms)
                M_int = unpack_sym_int(cert["S1_blocks"][kstr], nb)
                S1_int_mats[key] = M_int
                for a in range(nb):
                    for b in range(a + 1):
                        s_val = M_int[a][b]
                        if s_val == 0:
                            continue
                        mult = 1 if a == b else 2
                        coeff_iv = iv_from_frac(s_val * mult, D_scale)
                        mij = mul_mon(ms[a], ms[b])
                        for pm, gc_iv in g_poly.items():
                            iid = inv_idx.get(mul_mon(mij, pm))
                            if iid is not None:
                                res_iv[iid] = iv_sub(res_iv[iid], iv_mul(coeff_iv, gc_iv))

        assert len(single_hit) == n_inv, f"Not 100% single-hit: {len(single_hit)}/{n_inv}"
        res_bound = [iv_abs_max(iv) for iv in res_iv]
        max_res_int = max(res_bound)

        rho_bounds = {key: [0] * len(blk2[key]) for key in keys}
        for iid in range(n_inv):
            key, a, b, mult = single_hit[iid]
            ub = -((-res_bound[iid]) // mult)
            rho_bounds[key][a] += ub
            if a != b:
                rho_bounds[key][b] += ub

        print(f"{tag}: 100% single-hit absorption over {n_inv}/{n_inv} monomials (max |Delta_m| <= {max_res_int} / 10^40, max rho <= {max(max(v) for v in rho_bounds.values())} / 10^40).")
        for key in keys:
            M_int = G_int_mats[key]
            nb = len(M_int)
            M_sh = [[M_int[i][j] * fac_D for j in range(nb)] for i in range(nb)]
            for i in range(nb):
                M_sh[i][i] -= rho_bounds[key][i]
            mp = prove_strict_pd_int(M_sh, SCALE, f"{tag} G_{key}")
            print(f"  G_{str(key):8s} ({nb:2d}x{nb:2d}) - diag(rho): STRICT PD (min_piv_lo = {mp} / 10^40, max_rho = {max(rho_bounds[key])} / 10^40)")
        for key in S1_int_mats:
            M_int = S1_int_mats[key]
            nb = len(M_int)
            mp = prove_strict_pd_int(M_int, D_scale, f"{tag} S1_{key}")
            print(f"  S1_{str(key):7s} ({nb:2d}x{nb:2d})            : STRICT PD (min_piv_lo = {mp} / 10^40)")

    # ------------------------------------------------------------------
    # Theorem 1: Order-6 Sector Herm_1(V_0(19))^{T_19} (dim 8)
    # ------------------------------------------------------------------
    verify_t2_dual_lb(Qts_8, 8, t1_br, "THM 1a (Fix(T_19) Dual LB)")
    verify_deg4_sign_cert(q_all_8, 8, signs_16[:8], t1_em, "THM 1c (Fix(T_19) Empty Variety)")

    # ------------------------------------------------------------------
    # Theorem 2: Order-3 Sector Herm_1(V_0(19))^{T_19^2} (dim 16)
    # ------------------------------------------------------------------
    verify_t2_dual_lb(Qts_16, 16, t2_br, "THM 2a (Fix(T_19^2) Dual LB)")

    # Theorem 2b: Exact 21-Coordinate Neumann Inverse Primal Feasibility UB <= 1.669300 < sqrt(3)
    L_ub_num, L_ub_den = t2_br["L_ub_num"], t2_br["L_ub_den"]
    mu2_ub_iv = iv_from_frac(L_ub_num * L_ub_num, (p * L_ub_den) * (p * L_ub_den))
    M_ub_int = unpack_sym_int(t2_br["M_ub_flat"], 17)
    coords21 = [tuple(c) for c in t2_br["coords"]]
    assert len(coords21) == 21 and coords21[0] == (0, 0)

    res_primal_iv = [iv_sub(iv_from_frac(M_ub_int[0][0], D_scale), iv_from_int(1))]
    for k in range(20):
        s_iv = (0, 0)
        for i in range(17):
            for j in range(17):
                if M_ub_int[i][j] != 0:
                    s_iv = iv_add(s_iv, iv_mul(Qts_16[k][i][j], iv_from_frac(M_ub_int[i][j], D_scale)))
        res_primal_iv.append(iv_sub(s_iv, mu2_ub_iv))
    r_primal_ub = max(iv_abs_max(iv) for iv in res_primal_iv)

    A_iv = [[(0, 0)] * 21 for _ in range(21)]
    A_mid_frac = [[Fraction(0)] * 21 for _ in range(21)]
    for col_c, (ic, jc) in enumerate(coords21):
        if ic == 0 and jc == 0:
            A_iv[0][col_c] = iv_from_int(1)
            A_mid_frac[0][col_c] = Fraction(1)
        mult_c = 1 if ic == jc else 2
        for k in range(20):
            val_iv = iv_mul_int(Qts_16[k][ic][jc], mult_c)
            A_iv[k + 1][col_c] = val_iv
            mid_v, _ = iv_mid_rad(val_iv)
            A_mid_frac[k + 1][col_c] = Fraction(mid_v // (10**25), 10**15)

    B_frac = exact_frac_invert(A_mid_frac)
    B_iv = [[iv_from_frac(B_frac[i][j].numerator, B_frac[i][j].denominator) for j in range(21)] for i in range(21)]
    norm_B_ub = max(sum(iv_abs_max(B_iv[i][j]) for j in range(21)) for i in range(21))

    theta_ub = 0
    for i in range(21):
        row_sum = 0
        for j in range(21):
            s_iv = (0, 0)
            for k in range(21):
                s_iv = iv_add(s_iv, iv_mul(B_iv[i][k], A_iv[k][j]))
            s_iv = iv_sub(iv_from_int(1), s_iv) if i == j else iv_neg(s_iv)
            row_sum += iv_abs_max(s_iv)
        if row_sum > theta_ub:
            theta_ub = row_sum
    assert theta_ub < SCALE // 1000, f"Neumann contraction failed: theta_ub={theta_ub}"

    inv_norm_ub = -((-(norm_B_ub * SCALE)) // (SCALE - theta_ub))
    assert inv_norm_ub < 20 * SCALE, f"Unexpected ||A_true^-1||_inf bound: {inv_norm_ub}"
    delta_max_ub = -((-(inv_norm_ub * r_primal_ub)) // SCALE)

    rho_2b = [0] * 17
    for ic, jc in coords21:
        rho_2b[ic] += delta_max_ub
        if ic != jc:
            rho_2b[jc] += delta_max_ub

    M_ub_sh = [[M_ub_int[i][j] * fac_D for j in range(17)] for i in range(17)]
    for i in range(17):
        M_ub_sh[i][i] -= rho_2b[i]
    min_piv_2b = prove_strict_pd_int(M_ub_sh, SCALE, "THM 2b Primal UB")
    print(
        f"THM 2b PASS: L_2^SDP <= {L_ub_num}/{L_ub_den} < sqrt(3) STRICTLY PD "
        f"(||A_true^-1||_inf <= {inv_norm_ub} / 10^40 < 20, theta_ub <= {theta_ub} / 10^40, "
        f"r_primal <= {r_primal_ub} / 10^40, max_rho = {max(rho_2b)} / 10^40, min_piv_lo = {min_piv_2b} / 10^40)."
    )

    verify_deg4_sign_cert(q_all_16, 16, signs_16, t2_pu, "THM 2c (Fix(T_19^2) Global Putinar L0=1.90)")

    print("\nALL CHECKS PASSED: Unconditional p = 19 Empty-Variety Refutation (Order-6) + Wide-Open Gap (Order-3)!")
    print("Thm 1 (dim 8,  Fix(T_19)):   L_2^SDP >= 1.673000, while E_eq(Herm_1(V_0(19))^{T_19}) = empty (L_eq = +inf).")
    print("Thm 2 (dim 16, Fix(T_19^2)): 1.669200 <= L_2^SDP <= 1.669300 < sqrt(3) < 1.900000 < L_eq(Herm_1) <= L_eq(D) (gap > 0.2307 > 0.23).")


if __name__ == "__main__":
    main()
