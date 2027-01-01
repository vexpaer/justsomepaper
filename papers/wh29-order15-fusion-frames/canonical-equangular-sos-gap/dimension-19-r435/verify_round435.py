#!/usr/bin/env python3
"""
Standalone Zero-Float Outward-Rounded Interval Arithmetic Verifier for Round 435.
Proves unconditionally (with zero floating-point arithmetic, zero TrueDiv operators,
zero external libraries, true outward-rounded integer intervals at scale S = 10^40,
exact F_19 Gauss sums, and exact 61-coordinate Neumann-series inversion) on the
FULL UN-SYMMETRIZED 48-dimensional spaces Herm_1(V_0(19)) and D(V_0(19))
(NO symmetry constraints whatsoever on rho):

  1) Theorem 1 (Full 48-dim Dual LB):
       L_2^SDP(19; Herm_1(V_0(19))) >= 1.627100
     via 49x49 outward-interval Cholesky across all 60 <-I_2, F_Z>-orbits.

  2) Theorem 2 (Full 48-dim Primal UB + Simultaneous DPS-PPT Quantum-State Feasibility):
       1.627100 <= L_2^SDP(19; Herm_1(V_0(19)))
                 <= L_2^SDP,DPS-PPT(19; D(V_0(19)))
                <= 1.627200 < sqrt(3)  (canonical benchmark).
     An exact 61-coordinate Neumann-series inverse proves existence of an exact
     moment matrix M_tilde in S^49_{++} satisfying all 61 linear equalities identically
     at L_ub = 1.627200 < sqrt(3) AND simultaneously strictly interior to all four
     degree-2 quantum-state PSD cones on D(V_0(19)):
       (a) L_{M_tilde}(rho) > 0              (7x7 Hermitian, 14x14 real sym),
       (b) L_{M_tilde}(rho - rho^2) > 0      (7x7 Hermitian, 14x14 real sym),
       (c) L_{M_tilde}(rho (x) rho) > 0      (49x49 Hermitian, 98x98 real sym),
       (d) L_{M_tilde}(rho (x) rho^T) > 0    (49x49 Hermitian, 98x98 real sym).
"""

import base64
import hashlib
import json
import os
import zlib
from math import isqrt

SCALE = 10**40


# ==============================================================================
# 1. Exact Outward-Rounded Integer Interval Arithmetic at Scale S = 10^40
# ==============================================================================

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


def iv_abs_max(a):
    return max(-a[0], a[1])


def iv_mid_rad(a):
    mid = (a[0] + a[1]) // 2
    rad = max(mid - a[0], a[1] - mid)
    return mid, rad


C_ZERO = ((0, 0), (0, 0))
C_ONE = ((SCALE, SCALE), (0, 0))
C_NEG_I = ((0, 0), (-SCALE, -SCALE))


def civ_add(z, w):
    return (iv_add(z[0], w[0]), iv_add(z[1], w[1]))


def civ_sub(z, w):
    return (iv_sub(z[0], w[0]), iv_sub(z[1], w[1]))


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
# 2. Rigorous Outward-Rounded pi, cos, sin via Alternating Taylor Series
# ==============================================================================

def iv_atan_recip(m, terms=80):
    acc = (0, 0)
    m2 = m * m
    p_pow = m
    for k in range(terms):
        term = iv_from_frac(1, (2 * k + 1) * p_pow)
        acc = iv_add(acc, term) if (k % 2 == 0) else iv_sub(acc, term)
        p_pow *= m2
    rem = iv_from_frac(1, (2 * terms + 1) * p_pow)
    return (acc[0] - rem[1], acc[1] + rem[1])


def iv_pi():
    return iv_mul_int(iv_sub(iv_mul_int(iv_atan_recip(5, 80), 4), iv_atan_recip(239, 40)), 4)


def iv_cos_sin(x, terms=40):
    cos_acc = iv_from_int(1)
    sin_acc = x
    x2 = iv_sqr(x)
    pow_c = iv_from_int(1)
    pow_s = x
    fact_c = 1
    fact_s = 1
    for k in range(1, terms):
        pow_c = iv_mul(pow_c, x2)
        fact_c *= (2 * k - 1) * (2 * k)
        tc = iv_div_int(pow_c, fact_c)
        cos_acc = iv_add(cos_acc, tc) if (k % 2 == 0) else iv_sub(cos_acc, tc)

        pow_s = iv_mul(pow_s, x2)
        fact_s *= (2 * k) * (2 * k + 1)
        ts = iv_div_int(pow_s, fact_s)
        sin_acc = iv_add(sin_acc, ts) if (k % 2 == 0) else iv_sub(sin_acc, ts)

    rem_c = iv_div_int(iv_mul(pow_c, x2), fact_c * (2 * terms - 1) * (2 * terms))
    rem_s = iv_div_int(iv_mul(pow_s, x2), fact_s * (2 * terms) * (2 * terms + 1))
    rc = iv_abs_max(rem_c)
    rs = iv_abs_max(rem_s)
    return ((cos_acc[0] - rc, cos_acc[1] + rc), (sin_acc[0] - rs, sin_acc[1] + rs))


# ==============================================================================
# 3. Linear Algebra Helpers (Outward-Interval Cholesky & Hermitian Embedding)
# ==============================================================================

def cmat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = [[C_ZERO] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a_it = Ai[t]
            if a_it == C_ZERO:
                continue
            Bt = B[t]
            for j in range(n):
                b_tj = Bt[j]
                if b_tj != C_ZERO:
                    Ci[j] = civ_add(Ci[j], civ_mul(a_it, b_tj))
    return C


def cmat_dag(A):
    m = len(A)
    n = len(A[0])
    return [[civ_conj(A[i][j]) for i in range(m)] for j in range(n)]


def prove_strict_pd_int(M_int, M_scale, label):
    """Exact outward-rounded interval Cholesky proving M_int / M_scale > 0."""
    n = len(M_int)
    L = [[(0, 0)] * n for _ in range(n)]
    min_piv_lo = None
    for i in range(n):
        for j in range(i):
            s = iv_from_frac(M_int[i][j], M_scale)
            Li = L[i]
            Lj = L[j]
            for k in range(j):
                s = iv_sub(s, iv_mul(Li[k], Lj[k]))
            L[i][j] = iv_mul(s, iv_inv(L[j][j]))
        d = iv_from_frac(M_int[i][i], M_scale)
        Li = L[i]
        for k in range(i):
            d = iv_sub(d, iv_sqr(Li[k]))
        assert d[0] > 0, f"[{label}] Cholesky pivot {i} not strictly positive: {d}"
        if min_piv_lo is None or d[0] < min_piv_lo:
            min_piv_lo = d[0]
        L[i][i] = iv_sqrt(d)
    return min_piv_lo


def prove_herm_iv_strict_pd(H_iv, extra_op_shift, label):
    """
    Certify an m x m Hermitian interval matrix H_iv (perturbed by any Hermitian
    matrix with operator norm <= extra_op_shift / SCALE) is strictly positive
    definite by embedding into the 2m x 2m real symmetric matrix Phi(H) = [[A, -B], [B, A]]
    and running outward-interval Cholesky on Phi(H_mid) - diag(rho_iv + extra_op_shift).
    """
    m = len(H_iv)
    n2 = 2 * m
    M_mid = [[0] * n2 for _ in range(n2)]
    rho = [extra_op_shift] * n2
    for i in range(m):
        # Diagonal: imaginary part must enclose 0
        assert H_iv[i][i][1][0] <= 0 <= H_iv[i][i][1][1], f"[{label}] non-real diag {i}"
        mid_re, rad_re = iv_mid_rad(H_iv[i][i][0])
        M_mid[i][i] = M_mid[m + i][m + i] = mid_re
        rho[i] += rad_re
        rho[m + i] += rad_re
        for j in range(i + 1, m):
            # Intersect H[i][j] with conj(H[j][i]) for exact Hermitian symmetry
            re_lo = max(H_iv[i][j][0][0], H_iv[j][i][0][0])
            re_hi = min(H_iv[i][j][0][1], H_iv[j][i][0][1])
            im_lo = max(H_iv[i][j][1][0], -H_iv[j][i][1][1])
            im_hi = min(H_iv[i][j][1][1], -H_iv[j][i][1][0])
            assert re_lo <= re_hi and im_lo <= im_hi, f"[{label}] non-Hermitian ({i},{j})"
            mr, rr = iv_mid_rad((re_lo, re_hi))
            mi, ri = iv_mid_rad((im_lo, im_hi))
            # A[i,j] = A[j,i] = mr; -B[i,j] = -mi, B[j,i] = -mi; B[i,j] = mi, -B[j,i] = mi
            M_mid[i][j] = M_mid[j][i] = mr
            M_mid[m + i][m + j] = M_mid[m + j][m + i] = mr
            M_mid[i][m + j] = M_mid[m + j][i] = -mi
            M_mid[m + i][j] = M_mid[j][m + i] = mi
            rho[i] += rr + ri
            rho[j] += rr + ri
            rho[m + i] += rr + ri
            rho[m + j] += rr + ri
    for i in range(n2):
        M_mid[i][i] -= rho[i]
    min_piv = prove_strict_pd_int(M_mid, SCALE, label)
    return min_piv, max(rho)


def unpack_sym_int(flat_strs, n):
    M = [[0] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i + 1):
            v = int(flat_strs[idx])
            M[i][j] = M[j][i] = v
            idx += 1
    return M


# ==============================================================================
# 4. Embedded Canonical Integer Payload (zlib + base64)
# ==============================================================================
PAYLOAD_B64 = (
    "eNrsvd2qrsuSnHcrm33cA+r3rSofGh/aVyDERlbLIGi1hKS2DcL37nyyImqsZW2ML8At0T3nmmN83/tTlZUZGRH53/76n/76"
    "P/ylnn/4y1//c/xhxf/9n/72X/7tv/mnfxd/+2stf/ifv8a//e/lb//2P/7T3/79P/6f8c//qvzDX+o//KX9w1/6P/xl/MNf"
    "5j/85fvX8UP/tf7tH//l3/xT/MR/++v//Ld/+l//9s//8h/4kq+t+MD4gfyP//jv/pn/eD87/uP/wX/89//8X/ngv9ZvzdnL"
    "6vXwtbX2M/qpe/O3dU5v8/S58x/HLOMbX+9l5M/2Vk9Z3/fxt59Rxmx7nb3yZ2v8Uhtlj/uPo8w2+hp5cz9ttRq/WE754+fW"
    "r//5h+sfv2b0P33N9+cPbufvfHA7Y4/ezqzr712/7vXPF9HL93d+9X3wfRLva3v580V9f7ri9vfu/V3x/tP3tPXHJ/6V/N3f"
    "t7P/eBW1jj/+8OjfHx/5rH/6W/nzj86/80G/X9P/9NrP+PMl/p2v8a+29f33r/2tkPHn11z/zkP7/dc//+qfV1P783f++TG0"
    "+afXWv988fPPq3T/+a/f33kZf/6k9626CP9j/3sP9M+/6fUw/vqv/y+2bfvbf/rP//4/vI37L3/cuE0b91/++437b//jf/zP"
    "//hf4unFxiUklIgB/yoCStX/Hfq/k/9bI1TU/IkaEWPnH774T/lDNcJPXfmnrd/jD/X+2NHPt6J/4w/5oS1CUMuva92f0OLj"
    "68k/RVx6f7jfnX/q+afPn9/iy9v9uPjOdr/h+Dd68c/1CHnLf6jvTy0/rnMl+Yfun+rv33zD/EGfOnzrff7xT/3+Qlxba+9P"
    "x3/qeav9vP8Wf+pE3n81iq88/5TfNqouabyrzD/lr472fowwXt6f7s8NXwB/Gve/+WmO9wz5U3v/7ffHxr2Sz9//6XXxh378"
    "J/1UPP1+/3XnnzhI/heW2//2T/9GZ8L/8zD6mb23FvtTIaDPyZbTsfDz9dP2+aa2QmyJ0ttW4CmE1NPP3V+nDmLQ2frJ1mLT"
    "t55//VrvM+JKbpnylQhdrdzoO+Of+tfaDcbfWnXMG8nGOaeVsxSlRwSMNe6/7PjzGffY6Lt9Ea2/G3R/vrHL/rw914p/6Qqi"
    "I8Lg9937rN/58uPzL2O0s+OD8tPbV2ZcwzfqPf1q/ONZu+ocijuL3d/uzayx2uxLT6t98d/78rnyxSfucePPnq3ueY4+8ju7"
    "RESY+dcz147Py/ASb2OOCHj32ZyIL0UP+Js77uv+/q5l1dl8cqyIarPdd7LjUQ4ddGWcNuOZ9XtBtcbLrfPbPtXj0yMfuAdD"
    "7fHhcSH5T/GtmzvOhxj33uOV35fSe3wmp/D9CI7Nem5Ijf+8+4xIesNkPOm45vlNxcl44KPeY/Pj3Ig3VvWcIidZQ9+85mYN"
    "Fr/M1dre96u/WJdxcN2XVFmn7X5EPP9IZHq/yytueOxYO/nOS4lXXlbRMTXjzbZ7ES1+Pe5eKzt+IZ6WVnk7pQ0dvT/xJbHS"
    "513zNf77u6m4vNnjr3rf8ebq/u4rZZ+tWe7r3nX1yDbm1nLdLR7pvae4hFgh4yjj+WKxsmnuJcUdzVJ1qsd7jcziU5JVeI2z"
    "FX1XbAftp1FrjcV0r73VeI2r3KUaL+eLh+fFGYs/Pv9uk7ijPvxxP5zIXzy4ouc0zhd3cF9rLIN4c+0eomfGym03s4vcKrZ+"
    "v/cYS/18ddwD86dGjIjtdM/W2INxqbFH7z/NHat36N2PGstna1NE6GEdDKWg8d4KASUvNy4hts9dg3HExyqOj1Dm0XlQn4JQ"
    "bOWIQ3fVcfexuO7jXASDdrQA17dPuY/2izcTgezeU9zUzXZOjUfwKTz0+Jj4Vu3kSDdqmXcTtR1b/sy72Db7VanUXL1HZFtd"
    "GUS86B2r6D7g+M/xY7MrCT4rNti+VxOxMJZiRCq9s7i5dRyW4rHG29ZT+HaJZ1fuZ/Qaf9Rrj4jcSx3382Y8urF3c0Rp9Std"
    "+fT5Yg9OpVLx4GJxN6+9EfH0Xl882ogAVfl7xPu421jD9wf3t2M1T8WXWDi89pm/F2H+xIJQbtYiqYukq79zJFbzXfUttm48"
    "U+XIp0SMKndbnko013FQY7Py1fd7c/FGJCr3rXEabO/XuO6tSBmvp5IP3oj01UaBkz8We5Jtcw+rFcthxsJZWlGrRISbRzG0"
    "c8Nj6n3HqdZdONTGbellsQy/qicYLzwC86eKIoJ1fN0+OpTiElf1ARKHyeiqLmIDxEOrCkMRQSKsNyfY8XYiDe3b/3byR29I"
    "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"
)


def main():
    raw = zlib.decompress(base64.b64decode(PAYLOAD_B64))
    pl = json.loads(raw.decode("utf-8"))
    pl_sha = hashlib.sha256(raw).hexdigest()
    self_sha = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()

    p = pl["p"]
    r = pl["r"]
    D_scale = int(pl["D_scale"])
    assert p == 19 and r == 7 and SCALE % D_scale == 0
    fac_D = SCALE // D_scale
    inv2 = pow(2, -1, p)  # 10

    print(f"Round 435 Zero-Float Verifier (p={p}, r={r}, FULL 48-dim, SCALE=10^40)")
    print(f"Verifier SHA-256: {self_sha}")
    print(f"Payload  SHA-256: {pl_sha}")

    # ------------------------------------------------------------------
    # Step A: Exact F_19 Algebra, Quadratic Gauss Sums & 60 Orbit Partition
    # ------------------------------------------------------------------
    FZ = ((0, 18), (1, 18))

    def mat_mul_mod(A, B):
        return (
            ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p),
            ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p),
        )

    def legendre(a, q):
        v = pow(a % q, (q - 1) // 2, q)
        return -1 if v == q - 1 else v

    assert (FZ[0][0] * FZ[1][1] - FZ[0][1] * FZ[1][0]) % p == 1
    FZ2 = mat_mul_mod(FZ, FZ)
    FZ3 = mat_mul_mod(FZ2, FZ)
    assert FZ3 == ((1, 0), (0, 1))

    # Exact F_19 quadratic Gauss-sum proof of (U_Z_raw)^3 = -i I_19 and rank(P_0) = 7:
    #   inv2 = 10, b = 18 = -1 => inv_b = 18 = -1, a = 0, d = 18 = -1.
    #   Exponent in (U_Z_raw)_{x,y}: 10 * 18 * (18 x^2 - 2xy) = 10 x^2 + xy (mod 19).
    #   In (U_Z_raw)^2_{x,z}: sum_y omega^(10 y^2 + (x+z) y) = omega^(-10(x+z)^2) * (10/19) * g(19).
    #   Since p = 19 == 3 (mod 4), g(19) = +i sqrt(19) and (10/19) = -1 => (U_Z_raw)^3 = -i I_19.
    #   Hence U_Z := (-i) U_Z_raw satisfies U_Z^3 = I_19.
    #   Tr(U_Z_raw) = (11/19) * g(19)/sqrt(19) = (+1)(+i) = +i => Tr(U_Z) = (-i)(+i) = +1.
    #   Hence rank(P_0) = Tr(P_0) = (19 + 1 + 1) / 3 = 7 EXACTLY!
    assert (inv2 * 18 * 18) % p == 10 and (inv2 * 18 * (-2)) % p == 1
    assert legendre(10, p) == -1
    assert (10 + 1) % p == 11 and legendre(11, p) == 1
    assert (p + 1 + 1) == 3 * r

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
    assert len(orbs) == 60 and all(len(o) == 6 for o in orbs) and len(seen) == p * p - 1
    print("STEP A PASS: Exact F_19 Gauss sums ((U_Z)^3 = I_19, rank(P_0) = 7) & 60 <-I_2, F_Z>-orbits (360 nonzero points) verified.")

    # ------------------------------------------------------------------
    # Step B: Outward-Rounded Interval Construction of V_0(19) & H_all
    # ------------------------------------------------------------------
    pi_iv = iv_pi()
    two_pi_iv = iv_mul_int(pi_iv, 2)
    omega = [C_ONE] + [iv_cos_sin(iv_div_int(iv_mul_int(two_pi_iv, k), p)) for k in range(1, p)]
    inv_sqrt19 = iv_inv(iv_sqrt(iv_from_int(p)))
    inv_sqrt2 = iv_inv(iv_sqrt(iv_from_int(2)))

    U_Z_raw = [[C_ZERO] * p for _ in range(p)]
    for x in range(p):
        for y in range(p):
            ek = (10 * x * x + x * y) % p
            U_Z_raw[x][y] = civ_scale_iv(omega[ek], inv_sqrt19)
    U_Z = [[civ_mul(C_NEG_I, U_Z_raw[i][j]) for j in range(p)] for i in range(p)]
    U_Z2 = cmat_mul(U_Z, U_Z)
    P0 = [[C_ZERO] * p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            s = civ_add(U_Z[i][j], U_Z2[i][j])
            if i == j:
                s = civ_add(s, C_ONE)
            P0[i][j] = civ_div_int(s, 3)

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

    V0_gram = cmat_mul(V0_dag, V0)
    for i in range(r):
        for j in range(r):
            t_re = SCALE if i == j else 0
            assert V0_gram[i][j][0][0] <= t_re <= V0_gram[i][j][0][1]
            assert V0_gram[i][j][1][0] <= 0 <= V0_gram[i][j][1][1]

    # H_all_sparse = [I_7 / 7, H_1, ..., H_48] (exact orthonormal basis of Herm_0(C^7), NO symmetry restriction!)
    inv_7 = iv_from_frac(1, r)
    H_all_sparse = [[(i, i, (inv_7, (0, 0))) for i in range(r)]]
    for k in range(1, r):
        inv_n = iv_inv(iv_sqrt(iv_from_int(k * (k + 1))))
        entries = [(i, i, (inv_n, (0, 0))) for i in range(k)]
        entries.append((k, k, (iv_mul_int(inv_n, -k), (0, 0))))
        H_all_sparse.append(entries)
    for a in range(r):
        for b in range(a + 1, r):
            H_all_sparse.append([(a, b, (inv_sqrt2, (0, 0))), (b, a, (inv_sqrt2, (0, 0)))])
            H_all_sparse.append([(a, b, ((0, 0), iv_neg(inv_sqrt2))), (b, a, ((0, 0), inv_sqrt2))])
    assert len(H_all_sparse) == 49
    print("STEP B PASS: Outward interval V_0(19) (19x7) & full un-symmetrized basis H_1..H_48 built.")

    # ------------------------------------------------------------------
    # Step C: Outward-Rounded Interval Orbit Matrices Qt_k (49x49, k=0..59)
    # ------------------------------------------------------------------
    Qts = []
    for orb in orbs:
        a_orb, b_orb = orb[0]
        base = (a_orb * b_orb * inv2) % p
        DV0 = [[C_ZERO] * r for _ in range(p)]
        for x in range(p):
            ph = omega[(base + b_orb * x) % p]
            row_dst = (x + a_orb) % p
            Vx = V0[x]
            DV0[row_dst] = [civ_mul(ph, Vx[col]) for col in range(r)]
        Du = cmat_mul(V0_dag, DV0)

        c_all = []
        for entries in H_all_sparse:
            s = C_ZERO
            for u, v, val in entries:
                s = civ_add(s, civ_mul(val, Du[v][u]))
            c_all.append(s)

        Qt = [[(0, 0)] * 49 for _ in range(49)]
        for i in range(49):
            ci_re, ci_im = c_all[i][0], c_all[i][1]
            Qt[i][i] = iv_add(iv_sqr(ci_re), iv_sqr(ci_im))
            for j in range(i + 1, 49):
                val = iv_add(iv_mul(ci_re, c_all[j][0]), iv_mul(ci_im, c_all[j][1]))
                Qt[i][j] = Qt[j][i] = val
        Qts.append(Qt)

    max_qt_wid = max(Qt[i][j][1] - Qt[i][j][0] for Qt in Qts for i in range(49) for j in range(49))
    print(f"STEP C PASS: Outward interval 60 orbit matrices Qt_k (49x49) built (max Qt width = {max_qt_wid} / 10^40).")

    # ------------------------------------------------------------------
    # Theorem 1: Full 48-dim Dual LB >= 1.627100 (49x49 Strict PD)
    # ------------------------------------------------------------------
    t1 = pl["t1_dual"]
    L_lb_num, L_lb_den = t1["L_lb_num"], t1["L_lb_den"]
    gam_lb_iv = iv_from_frac(L_lb_num * L_lb_num, (p * L_lb_den) * (p * L_lb_den))
    w_lb_int = [int(s) for s in t1["w_lb_int"]]
    assert len(w_lb_int) == 60 and sum(w_lb_int) == D_scale
    w_lb_iv = [iv_from_frac(v, D_scale) for v in w_lb_int]
    M_dual_iv = [[(0, 0)] * 49 for _ in range(49)]
    for k in range(60):
        wk = w_lb_iv[k]
        Qtk = Qts[k]
        for i in range(49):
            for j in range(i, 49):
                M_dual_iv[i][j] = iv_add(M_dual_iv[i][j], iv_mul(wk, Qtk[i][j]))
    M_dual_iv[0][0] = iv_sub(M_dual_iv[0][0], gam_lb_iv)

    M_mid = [[0] * 49 for _ in range(49)]
    rho_1 = [0] * 49
    for i in range(49):
        for j in range(i, 49):
            mid, rad = iv_mid_rad(M_dual_iv[i][j])
            M_mid[i][j] = M_mid[j][i] = mid
            rho_1[i] += rad
            if i != j:
                rho_1[j] += rad
    for i in range(49):
        M_mid[i][i] -= rho_1[i]
    min_piv_1 = prove_strict_pd_int(M_mid, SCALE, "THM 1 Full 48-dim Dual LB")
    print(f"THM 1 PASS: L_2^SDP(19; Herm_1(V_0(19))) >= {L_lb_num}/{L_lb_den} STRICTLY PD (min_piv_lo = {min_piv_1} / 10^40, max_rad = {max(rho_1)} / 10^40).")

    # ------------------------------------------------------------------
    # Theorem 2a: Exact 61-Coordinate Neumann-Series Primal UB <= 1.627200 < sqrt(3)
    # ------------------------------------------------------------------
    t2 = pl["t2_primal"]
    L_ub_num, L_ub_den = t2["L_ub_num"], t2["L_ub_den"]
    assert L_ub_num * L_ub_num < 3 * L_ub_den * L_ub_den  # Exact L_ub < sqrt(3)
    mu2_ub_iv = iv_from_frac(L_ub_num * L_ub_num, (p * L_ub_den) * (p * L_ub_den))
    M_ub_int = unpack_sym_int(t2["M_ub_flat"], 49)
    coords61 = [tuple(c) for c in t2["coords61"]]
    assert len(coords61) == 61 and coords61[0] == (0, 0)

    res_primal_iv = [iv_sub(iv_from_frac(M_ub_int[0][0], D_scale), iv_from_int(1))]
    for k in range(60):
        s_iv = (0, 0)
        Qtk = Qts[k]
        for i in range(49):
            Mi = M_ub_int[i]
            Qti = Qtk[i]
            for j in range(49):
                if Mi[j] != 0:
                    s_iv = iv_add(s_iv, iv_mul(Qti[j], iv_from_frac(Mi[j], D_scale)))
        res_primal_iv.append(iv_sub(s_iv, mu2_ub_iv))
    r_primal_ub = max(iv_abs_max(iv) for iv in res_primal_iv)

    A_iv = [[(0, 0)] * 61 for _ in range(61)]
    for col_c, (ic, jc) in enumerate(coords61):
        if ic == 0 and jc == 0:
            A_iv[0][col_c] = iv_from_int(1)
        mult_c = 1 if ic == jc else 2
        for k in range(60):
            A_iv[k + 1][col_c] = iv_mul_int(Qts[k][ic][jc], mult_c)

    B61_flat = [int(s) for s in t2["B61_flat"]]
    B_iv = [[iv_from_frac(B61_flat[i * 61 + j], D_scale) for j in range(61)] for i in range(61)]
    norm_B_ub = max(sum(iv_abs_max(B_iv[i][j]) for j in range(61)) for i in range(61))

    theta_ub = 0
    for i in range(61):
        row_sum = 0
        Bi = B_iv[i]
        for j in range(61):
            s_iv = (0, 0)
            for k in range(61):
                s_iv = iv_add(s_iv, iv_mul(Bi[k], A_iv[k][j]))
            s_iv = iv_sub(iv_from_int(1), s_iv) if i == j else iv_neg(s_iv)
            row_sum += iv_abs_max(s_iv)
        if row_sum > theta_ub:
            theta_ub = row_sum
    assert theta_ub < SCALE // 1000, f"Neumann contraction failed: theta_ub={theta_ub}"

    inv_norm_ub = -((-(norm_B_ub * SCALE)) // (SCALE - theta_ub))
    assert inv_norm_ub < 30 * SCALE, f"Unexpected ||A_true^-1||_inf bound: {inv_norm_ub}"
    delta_max_ub = -((-(inv_norm_ub * r_primal_ub)) // SCALE)

    rho_2a = [0] * 49
    for ic, jc in coords61:
        rho_2a[ic] += delta_max_ub
        if ic != jc:
            rho_2a[jc] += delta_max_ub

    M_ub_sh = [[M_ub_int[i][j] * fac_D for j in range(49)] for i in range(49)]
    for i in range(49):
        M_ub_sh[i][i] -= rho_2a[i]
    min_piv_2a = prove_strict_pd_int(M_ub_sh, SCALE, "THM 2a Full 48-dim Primal UB")
    print(
        f"THM 2a PASS: L_2^SDP(19; Herm_1(V_0(19))) <= {L_ub_num}/{L_ub_den} < sqrt(3) STRICTLY PD "
        f"(||A_true^-1||_inf <= {inv_norm_ub} / 10^40 < 30, theta_ub <= {theta_ub} / 10^40, "
        f"r_primal <= {r_primal_ub} / 10^40, max_rho = {max(rho_2a)} / 10^40, min_piv_lo = {min_piv_2a} / 10^40)."
    )

    # ------------------------------------------------------------------
    # Theorem 2b: Simultaneous Strict Interior Feasibility of M_tilde in ALL FOUR
    # Degree-2 Quantum-State PSD Cones on D(V_0(19)):
    #   (1) L_{M_tilde}(rho) > 0              (7x7 Hermitian)
    #   (2) L_{M_tilde}(rho - rho^2) > 0      (7x7 Hermitian)
    #   (3) L_{M_tilde}(rho (x) rho) > 0      (49x49 Hermitian)
    #   (4) L_{M_tilde}(rho (x) rho^T) > 0    (49x49 Hermitian)
    # Since ||H_i||_op <= 1 for all i=0..48 and ||Delta(delta)||_l1 <= 122 * delta_max_ub,
    # the operator-norm shift from Delta(delta) is <= 122 * delta_max_ub (244 for rho - rho^2).
    # ------------------------------------------------------------------
    op_shift_1 = 122 * delta_max_ub
    op_shift_2 = 244 * delta_max_ub

    # (1) L_{M_ub}(rho) = sum_i M_ub[0, i] H_i
    R_lin = [[C_ZERO] * r for _ in range(r)]
    for i in range(49):
        mi = iv_from_frac(M_ub_int[0][i], D_scale)
        for u, v, val in H_all_sparse[i]:
            R_lin[u][v] = civ_add(R_lin[u][v], civ_scale_iv(val, mi))
    mp_rho, rh_rho = prove_herm_iv_strict_pd(R_lin, op_shift_1, "THM 2b(1) L(rho)")
    print(f"THM 2b(1) PASS: L_{{M_tilde}}(rho) (7x7 Herm) STRICT PD (min_piv_lo = {mp_rho} / 10^40, max_rho = {rh_rho} / 10^40).")

    # (2) L_{M_ub}(rho - rho^2): compute L_{M_ub}(rho^2) = sum_{i,j} M_ub[i,j] H_i H_j
    R_sq = [[C_ZERO] * r for _ in range(r)]
    for i in range(49):
        Hi = H_all_sparse[i]
        Mi = M_ub_int[i]
        for j in range(49):
            mij_int = Mi[j]
            if mij_int == 0:
                continue
            mij = iv_from_frac(mij_int, D_scale)
            Hj = H_all_sparse[j]
            for u, k1, val1 in Hi:
                for k2, v, val2 in Hj:
                    if k1 == k2:
                        R_sq[u][v] = civ_add(R_sq[u][v], civ_scale_iv(civ_mul(val1, val2), mij))
    R_diff = [[civ_sub(R_lin[u][v], R_sq[u][v]) for v in range(r)] for u in range(r)]
    mp_diff, rh_diff = prove_herm_iv_strict_pd(R_diff, op_shift_2, "THM 2b(2) L(rho - rho^2)")
    print(f"THM 2b(2) PASS: L_{{M_tilde}}(rho - rho^2) (7x7 Herm) STRICT PD (min_piv_lo = {mp_diff} / 10^40, max_rho = {rh_diff} / 10^40).")

    # (3) L_{M_ub}(rho (x) rho) and (4) L_{M_ub}(rho (x) rho^T) (49x49 Hermitian)
    R_tens = [[C_ZERO] * 49 for _ in range(49)]
    for i in range(49):
        Hi = H_all_sparse[i]
        Mi = M_ub_int[i]
        for j in range(49):
            mij_int = Mi[j]
            if mij_int == 0:
                continue
            mij = iv_from_frac(mij_int, D_scale)
            Hj = H_all_sparse[j]
            for u1, v1, val1 in Hi:
                for u2, v2, val2 in Hj:
                    row_t = u1 * r + u2
                    col_t = v1 * r + v2
                    R_tens[row_t][col_t] = civ_add(R_tens[row_t][col_t], civ_scale_iv(civ_mul(val1, val2), mij))
    mp_tens, rh_tens = prove_herm_iv_strict_pd(R_tens, op_shift_1, "THM 2b(3) L(rho (x) rho)")
    print(f"THM 2b(3) PASS: L_{{M_tilde}}(rho (x) rho) (49x49 Herm) STRICT PD (min_piv_lo = {mp_tens} / 10^40, max_rho = {rh_tens} / 10^40).")

    # Partial transpose on second tensor factor: (u1, u2; v1, v2) -> (u1, v2; v1, u2)
    R_pt = [[C_ZERO] * 49 for _ in range(49)]
    for u1 in range(r):
        for u2 in range(r):
            for v1 in range(r):
                for v2 in range(r):
                    R_pt[u1 * r + v2][v1 * r + u2] = R_tens[u1 * r + u2][v1 * r + v2]
    mp_pt, rh_pt = prove_herm_iv_strict_pd(R_pt, op_shift_1, "THM 2b(4) L(rho (x) rho^T)")
    print(f"THM 2b(4) PASS: L_{{M_tilde}}(rho (x) rho^T) (49x49 Herm) STRICT PD (min_piv_lo = {mp_pt} / 10^40, max_rho = {rh_pt} / 10^40).")

    print("\nALL CHECKS PASSED: Unconditional FULL 48-dim p = 19 Tight Sub-sqrt(3) Bracket + Four-cone feasibility!")
    print("  1.627100 <= L_2^SDP(19; Herm_1(V_0(19))) <= L_2^SDP,DPS-PPT(19; D(V_0(19))) <= 1.627200 < sqrt(3).")


if __name__ == "__main__":
    main()
