#!/usr/bin/env python3
"""
Standalone Zero-Float, Zero-TrueDiv Outward-Rounded Interval Arithmetic Verifier for Round 437.
Proves unconditionally (with zero floating-point literals, zero TrueDiv operators,
zero external libraries, true outward-rounded integer intervals at scale S = 10^40):

  1) Theorem 1 (Exact Equation-count dichotomy across Primes p = 1 mod 3):
       n(p) - (m(p) - 1) = (-p^2 + 8p + 11) / 18 > 0  <=>  p = 7.

  2) Theorem 2 (Unconditional Existence of a Genuine Full-Rank Mixed Equiangular
     Quantum State rho* in D_{++}(V_0(7)) Strictly Below the Canonical Benchmark sqrt(3)):
     Via exact 8x8 Newton-Kantorovich contraction in S = 10^40 intervals (h < 10^-9 << 1/2),
     there exists an exact rho* in D_{++}(V_0(7)) (Tr(rho*) = 1, lambda_min(rho*) > 0.1462 > 0)
     equiangular over all 48 nonzero points of F_7^2 with:
       1.347793 < L(rho*) < 1.347795 < sqrt(3) << L_SIC(7) = 7/sqrt(8).
     Combined with merged R430 rev 2 (ae1616a6) and R432 (24266339), this pins
       1.347700 <= L_eq(7; Herm_1(V_0(7))) <= L_eq(7; D(V_0(7))) <= 1.347795 < sqrt(3)
     and proves the non-relaxed phase transition across sqrt(3) between p = 7 and p = 13.

  3) Theorem 3 (Completion of the Four-Prime Unsymmetrized 4-Cone DPS-PPT Feasibility Tower):
     Simultaneous strict interior certification of all 4 degree-2 quantum-state cones
     (rho, rho - rho^2, rho (x) rho, rho (x) rho^T > 0) via exact Neumann-series inversion on:
       - FULL unsymmetrized D(V_0(7))  (dim 8,  all 8  orbits, L_ub = 1.347570),
       - FULL unsymmetrized D(V_0(13)) (dim 24, all 28 orbits, L_ub = 1.582900),
     completing the 4-prime tower p in {7, 13, 19, 31} subset L_17 together with R435 & R436.
"""

import base64
import hashlib
import json
import zlib
from math import isqrt

SCALE = 10**40

PAYLOAD_B64 = (
    "eNq9nFuPfcmR1b+K1a+4pLxfeEQ8whsPSNao5RkbsPB4Wr6gkUb+7qxfxorzbzfNCAmE291VderUPntnxmXFihX5L9/9++//"
    "9A+//v1vv/u3v6jlR//75S+++4/l53/1fvmf/7Vf/qef/k6v/bC//8N/1yv/8t0/l+9/94c/69tfffdVZ+vnrl7nLHt8p/f1"
    "pn/GOKXM0njh67S5Z+1Db5uTV0ZrZa/Z79ZXXth9jnv0Z2fs90JtY5VzR1un3sMr9+iHfdrd/d73ljnX0qXHmrN/93d65c/f"
    "bqtNrv4+a5XS4j50P1Vv5ds2tq78vq33rvvu/Ovuu0+8VR9zFt/OPVZ7l/93ev7v/8vvf/2jj+m7zjv6qaXX8T7ua5WpBWl7"
    "3LnLiuev+txx+r71jnip6pNuv6OuMWv8YT/60KXn7rWut0xfo91Tru65aS2v37X60l9pOXuLd71nXbf2NWMDzr5tdFZ8zfKe"
    "4dbSSlt655jvBo7ezc+rntPflZtW8qy6x2BZ38oVLrnb1HXWe8/QH922Rr9tXr+nnTma3tdGLOJb76rnqP0919r7lnrGlJWM"
    "d8O19t7OPXrKvWLVqrZGSznb1p6fHU9x9y56jn5Lf1feo9eyT5/7nHiuvStWNNvUNoQhTTZDRqmbLuXbrrdbx70zHnSUUe64"
    "u5z1FqMX3cYuY7d65nusrh+PdvSWMmIvdql3lS07XzPMT/uydq1a13HiwuW0dWU4685YwXp7k1Hr2e4e55vhFf1cvRhXH9S7"
    "llPPGRtxyqijaWnmae8ROpeRLRRZyHhLcdqR1XVu0LtXpnZd9qP31hqvlK3baEWmVt9j6pvFfWih5WrfbF8X0obYL6oee2Iv"
    "5fRqi9OHtF5kF/pv2CUvrVF6uSds7qvqfpqWWdt6u6819WQysaUVS7dbdZSpj+wykvhDhQ8t4p63a6PWNzfUAuhrXHu1ovuU"
    "7Y1hL5PVaQMuNn1967JSPX/VI68x4qXdtF9Fm6gl9wMf/cnGt4c3QBFMq6oHqRVb9ru0iHtUmUgf9VtAmLr5ElvLT+u2Kqu4"
    "ZYRZs7T1KhCOHbGDS+upZDi6rd1jL6ee/chetQdhsrrKkjVurVV5n3/05qJ/jgw0Aqbeo1DZa5Otr5FhSc+mKyv2/TXC829+"
    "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"
)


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


def iv_div_pos_int(a, k):
    lo = a[0] // k
    hi_q, hi_r = divmod(a[1], k)
    hi = hi_q if hi_r == 0 else hi_q + 1
    return (lo, hi)


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    mn = p1 if p1 < p2 else p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1 if p1 > p2 else p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    lo = mn // SCALE
    hi_q, hi_r = divmod(mx, SCALE)
    hi = hi_q if hi_r == 0 else hi_q + 1
    return (lo, hi)


def iv_sq(a):
    if a[0] >= 0:
        mn = a[0] * a[0]
        mx = a[1] * a[1]
    elif a[1] <= 0:
        mn = a[1] * a[1]
        mx = a[0] * a[0]
    else:
        mn = 0
        a0 = -a[0]
        mx = a0 * a0 if a0 > a[1] else a[1] * a[1]
    lo = mn // SCALE
    hi_q, hi_r = divmod(mx, SCALE)
    hi = hi_q if hi_r == 0 else hi_q + 1
    return (lo, hi)


def iv_div(a, b):
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("Interval division by interval containing zero")
    if b[0] > 0:
        if a[0] >= 0:
            lo = (a[0] * SCALE) // b[1]
            hi_q, hi_r = divmod(a[1] * SCALE, b[0])
            hi = hi_q if hi_r == 0 else hi_q + 1
        elif a[1] <= 0:
            lo = (a[0] * SCALE) // b[0]
            hi_q, hi_r = divmod(a[1] * SCALE, b[1])
            hi = hi_q if hi_r == 0 else hi_q + 1
        else:
            lo = (a[0] * SCALE) // b[0]
            hi_q, hi_r = divmod(a[1] * SCALE, b[0])
            hi = hi_q if hi_r == 0 else hi_q + 1
        return (lo, hi)
    return iv_div(iv_neg(a), iv_neg(b))


def iv_sqrt(a):
    if a[0] < 0:
        raise ValueError("Interval sqrt of negative lower bound")
    lo = isqrt(a[0] * SCALE)
    hi_base = isqrt(a[1] * SCALE)
    hi = hi_base if hi_base * hi_base == a[1] * SCALE else hi_base + 1
    return (lo, hi)


def iv_abs_ub(a):
    x = -a[0] if a[0] < 0 else a[0]
    y = -a[1] if a[1] < 0 else a[1]
    return x if x > y else y


def fmt_scaled(val, digits=8):
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    int_part, frac_part = divmod(av, SCALE)
    frac_str = str(frac_part).zfill(40)[:digits]
    return f"{sign}{int_part}.{frac_str}"


def fmt_sci(val, sig=6):
    if val == 0:
        return "0"
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    s = str(av)
    exp = len(s) - 1 - 40
    mant = s[: sig + 1]
    if len(mant) < sig + 1:
        mant = mant + "0" * (sig + 1 - len(mant))
    return f"{sign}{mant[0]}.{mant[1:]}e{exp:+d}"


def civ_add(z1, z2):
    return (iv_add(z1[0], z2[0]), iv_add(z1[1], z2[1]))


def civ_sub(z1, z2):
    return (iv_sub(z1[0], z2[0]), iv_sub(z1[1], z2[1]))


def civ_conj(z):
    return (z[0], iv_neg(z[1]))


def civ_mul(z1, z2):
    re = iv_sub(iv_mul(z1[0], z2[0]), iv_mul(z1[1], z2[1]))
    im = iv_add(iv_mul(z1[0], z2[1]), iv_mul(z1[1], z2[0]))
    return (re, im)


def civ_mul_real(z, r_iv):
    return (iv_mul(z[0], r_iv), iv_mul(z[1], r_iv))


def civ_norm2(z):
    return iv_add(iv_sq(z[0]), iv_sq(z[1]))


# ==============================================================================
# 2. Certified pi and Roots of Unity via Machin's Formula & Quadrant Reduction
# ==============================================================================

def iv_atan_inv(m):
    lo = 0
    hi = 0
    m2 = m * m
    pow_m = m
    k = 0
    while True:
        den = (2 * k + 1) * pow_m
        term = iv_from_frac(1, den)
        if k % 2 == 0:
            lo += term[0]
            hi += term[1]
        else:
            lo -= term[1]
            hi -= term[0]
        if term[1] <= 1:
            lo -= term[1]
            hi += term[1]
            break
        pow_m *= m2
        k += 1
    return (lo, hi)


def iv_pi():
    return iv_sub(iv_mul_int(iv_atan_inv(5), 16), iv_mul_int(iv_atan_inv(239), 4))


def iv_cos_sin_small(x):
    one = iv_from_int(1)
    c_lo, c_hi = one
    s_lo, s_hi = x
    x2 = iv_mul(x, x)
    term_c = one
    term_s = x
    for k in range(1, 35):
        term_c = iv_div_pos_int(iv_mul(term_c, x2), (2 * k - 1) * (2 * k))
        term_s = iv_div_pos_int(iv_mul(term_s, x2), (2 * k) * (2 * k + 1))
        if k % 2 == 1:
            c_lo -= term_c[1]
            c_hi -= term_c[0]
            s_lo -= term_s[1]
            s_hi -= term_s[0]
        else:
            c_lo += term_c[0]
            c_hi += term_c[1]
            s_lo += term_s[0]
            s_hi += term_s[1]
    return ((c_lo - 2, c_hi + 2), (s_lo - 2, s_hi + 2))


def build_roots_of_unity(p):
    pi_iv = iv_pi()
    two_pi = iv_mul_int(pi_iv, 2)
    roots = []
    for k in range(p):
        if k == 0:
            roots.append((iv_from_int(1), iv_from_int(0)))
            continue
        if 4 * k <= p:
            ang = iv_div_pos_int(iv_mul_int(two_pi, k), p)
            c, s = iv_cos_sin_small(ang)
            roots.append((c, s))
        elif 2 * k <= p:
            ang = iv_div_pos_int(iv_mul_int(pi_iv, p - 2 * k), p)
            c, s = iv_cos_sin_small(ang)
            roots.append((iv_neg(c), s))
        elif 4 * k <= 3 * p:
            ang = iv_div_pos_int(iv_mul_int(pi_iv, 2 * k - p), p)
            c, s = iv_cos_sin_small(ang)
            roots.append((iv_neg(c), iv_neg(s)))
        else:
            ang = iv_div_pos_int(iv_mul_int(two_pi, p - k), p)
            c, s = iv_cos_sin_small(ang)
            roots.append((c, iv_neg(s)))
    return roots


# ==============================================================================
# 3. Fast Outward-Rounded Interval Cholesky & Hermitian Embedding
# ==============================================================================

def iv_cholesky(M):
    N = len(M)
    L_lo = [[0] * N for _ in range(N)]
    L_hi = [[0] * N for _ in range(N)]
    min_piv_sq_lo = None
    S = SCALE
    for i in range(N):
        Li_lo = L_lo[i]
        Li_hi = L_hi[i]
        for j in range(i):
            Lj_lo = L_lo[j]
            Lj_hi = L_hi[j]
            s_lo, s_hi = M[i][j]
            acc_lo = 0
            acc_hi = 0
            for k in range(j):
                a0, a1 = Li_lo[k], Li_hi[k]
                b0, b1 = Lj_lo[k], Lj_hi[k]
                p1, p2, p3, p4 = a0 * b0, a0 * b1, a1 * b0, a1 * b1
                mn = p1 if p1 < p2 else p2
                if p3 < mn:
                    mn = p3
                if p4 < mn:
                    mn = p4
                mx = p1 if p1 > p2 else p2
                if p3 > mx:
                    mx = p3
                if p4 > mx:
                    mx = p4
                acc_lo += mn
                acc_hi += mx
            sum_lo = acc_lo // S
            hq, hr = divmod(acc_hi, S)
            sum_hi = hq if hr == 0 else hq + 1
            q_iv = iv_div((s_lo - sum_hi, s_hi - sum_lo), (Lj_lo[j], Lj_hi[j]))
            Li_lo[j], Li_hi[j] = q_iv[0], q_iv[1]
        d_lo, d_hi = M[i][i]
        acc_lo = 0
        acc_hi = 0
        for k in range(i):
            a0, a1 = Li_lo[k], Li_hi[k]
            if a0 >= 0:
                acc_lo += a0 * a0
                acc_hi += a1 * a1
            elif a1 <= 0:
                acc_lo += a1 * a1
                acc_hi += a0 * a0
            else:
                a0n = -a0
                acc_hi += a0n * a0n if a0n > a1 else a1 * a1
        sum_lo = acc_lo // S
        hq, hr = divmod(acc_hi, S)
        sum_hi = hq if hr == 0 else hq + 1
        piv_sq = (d_lo - sum_hi, d_hi - sum_lo)
        assert piv_sq[0] > 0, f"Cholesky failed at pivot {i}: piv_sq_lo = {fmt_sci(piv_sq[0])}"
        if min_piv_sq_lo is None or piv_sq[0] < min_piv_sq_lo:
            min_piv_sq_lo = piv_sq[0]
        piv = iv_sqrt(piv_sq)
        Li_lo[i], Li_hi[i] = piv[0], piv[1]
    return min_piv_sq_lo


def herm_to_real_sym(H_re, H_im):
    m = len(H_re)
    for i in range(m):
        assert iv_abs_ub(H_im[i][i]) < 10**20
        for j in range(i + 1, m):
            assert iv_abs_ub(iv_sub(H_re[i][j], H_re[j][i])) < 10**20
            assert iv_abs_ub(iv_add(H_im[i][j], H_im[j][i])) < 10**20
    R = [[(0, 0)] * (2 * m) for _ in range(2 * m)]
    for i in range(m):
        for j in range(m):
            re_ij = H_re[i][j]
            im_ij = H_im[i][j]
            R[i][j] = re_ij
            R[m + i][m + j] = re_ij
            R[i][m + j] = iv_neg(im_ij)
            R[m + i][j] = im_ij
    return R


# ==============================================================================
# 4. Exact Zauner Eigenspace & Orbit Builder for Prime p = 1 mod 3
# ==============================================================================

def build_prime_geometry(p, phase_tag, v0_col_idx):
    r = (p + 2) // 3
    n = r * r - 1
    inv2 = pow(2, -1, p)
    roots = build_roots_of_unity(p)
    sqrt_p = iv_sqrt(iv_from_int(p))
    inv_sqrt_p = iv_div(iv_from_int(1), sqrt_p)
    zero_iv = iv_from_int(0)

    # Verify quadratic Gauss sum G_p = sqrt(p) if p=1 mod 4 else +i*sqrt(p)
    gs_re = zero_iv
    gs_im = zero_iv
    for x in range(p):
        rt = roots[(x * x) % p]
        gs_re = iv_add(gs_re, rt[0])
        gs_im = iv_add(gs_im, rt[1])
    if p % 4 == 1:
        gs_err = max(iv_abs_ub(iv_sub(gs_re, sqrt_p)), iv_abs_ub(gs_im))
    else:
        gs_err = max(iv_abs_ub(gs_re), iv_abs_ub(iv_sub(gs_im, sqrt_p)))
    assert gs_err < 10**6

    FZ = [[0, p - 1], [1, p - 1]]
    negI2 = [[p - 1, 0], [0, p - 1]]
    inv_b_Z = pow(FZ[0][1], -1, p)
    U_Z = [[None] * p for _ in range(p)]
    for x in range(p):
        for y in range(p):
            ph = (inv2 * inv_b_Z * (FZ[1][1] * x * x - 2 * x * y + FZ[0][0] * y * y)) % p
            rt = roots[ph]
            if phase_tag == "+i":
                val = (iv_neg(rt[1]), rt[0])
            elif phase_tag == "-i":
                val = (rt[1], iv_neg(rt[0]))
            elif phase_tag == "-1":
                val = (iv_neg(rt[0]), iv_neg(rt[1]))
            else:
                val = rt
            U_Z[x][y] = (iv_mul(val[0], inv_sqrt_p), iv_mul(val[1], inv_sqrt_p))

    def cmat_mul(A, B):
        m_r, m_k, m_c = len(A), len(B), len(B[0])
        C = [[None] * m_c for _ in range(m_r)]
        for i in range(m_r):
            for j in range(m_c):
                s = (zero_iv, zero_iv)
                for k in range(m_k):
                    s = civ_add(s, civ_mul(A[i][k], B[k][j]))
                C[i][j] = s
        return C

    U_Z2 = cmat_mul(U_Z, U_Z)
    U_Z3 = cmat_mul(U_Z2, U_Z)
    max_uz3_err = 0
    for i in range(p):
        for j in range(p):
            tgt = (iv_from_int(1), zero_iv) if i == j else (zero_iv, zero_iv)
            diff = civ_sub(U_Z3[i][j], tgt)
            e = max(iv_abs_ub(diff[0]), iv_abs_ub(diff[1]))
            if e > max_uz3_err:
                max_uz3_err = e
    assert max_uz3_err < 10**6

    P0 = [[None] * p for _ in range(p)]
    tr_re = zero_iv
    tr_im = zero_iv
    for i in range(p):
        for j in range(p):
            s = civ_add(U_Z[i][j], U_Z2[i][j])
            if i == j:
                s = (iv_add(s[0], iv_from_int(1)), s[1])
            P0[i][j] = (iv_div_pos_int(s[0], 3), iv_div_pos_int(s[1], 3))
        tr_re = iv_add(tr_re, P0[i][i][0])
        tr_im = iv_add(tr_im, P0[i][i][1])
    assert iv_abs_ub(iv_sub(tr_re, iv_from_int(r))) < 10**6
    assert iv_abs_ub(tr_im) < 10**6

    # Deterministic Gram-Schmidt -> V0 (p x r)
    V0_cols = []
    for col_j in v0_col_idx:
        v = [P0[i][col_j] for i in range(p)]
        for u in V0_cols:
            dot = (zero_iv, zero_iv)
            for i in range(p):
                dot = civ_add(dot, civ_mul(civ_conj(u[i]), v[i]))
            for i in range(p):
                v[i] = civ_sub(v[i], civ_mul(dot, u[i]))
        nrm2 = zero_iv
        for i in range(p):
            nrm2 = iv_add(nrm2, civ_norm2(v[i]))
        inv_nrm = iv_div(iv_from_int(1), iv_sqrt(nrm2))
        V0_cols.append([civ_mul_real(v[i], inv_nrm) for i in range(p)])

    # Check V0^H V0 = I_r and U_Z V0 = V0
    max_orth = 0
    for a in range(r):
        for b in range(r):
            dot = (zero_iv, zero_iv)
            for i in range(p):
                dot = civ_add(dot, civ_mul(civ_conj(V0_cols[a][i]), V0_cols[b][i]))
            tgt = (iv_from_int(1), zero_iv) if a == b else (zero_iv, zero_iv)
            diff = civ_sub(dot, tgt)
            e = max(iv_abs_ub(diff[0]), iv_abs_ub(diff[1]))
            if e > max_orth:
                max_orth = e
    assert max_orth < 10**14

    max_uzv = 0
    for a in range(r):
        va = V0_cols[a]
        for i in range(p):
            acc = (zero_iv, zero_iv)
            for k in range(p):
                acc = civ_add(acc, civ_mul(U_Z[i][k], va[k]))
            diff = civ_sub(acc, va[i])
            e = max(iv_abs_ub(diff[0]), iv_abs_ub(diff[1]))
            if e > max_uzv:
                max_uzv = e
    assert max_uzv < 10**14

    # Sparse Gell-Mann basis H_sparse
    H_sparse = []
    inv_sqrt2 = iv_div(iv_from_int(1), iv_sqrt(iv_from_int(2)))
    for k in range(1, r):
        inv_nrm = iv_div(iv_from_int(1), iv_sqrt(iv_from_int(k * (k + 1))))
        entries = [(a, a, (inv_nrm, zero_iv)) for a in range(k)]
        entries.append((k, k, (iv_mul_int(inv_nrm, -k), zero_iv)))
        H_sparse.append(entries)
    for a in range(r):
        for b in range(a + 1, r):
            H_sparse.append([(a, b, (inv_sqrt2, zero_iv)), (b, a, (inv_sqrt2, zero_iv))])
            H_sparse.append([(a, b, (zero_iv, iv_neg(inv_sqrt2))), (b, a, (zero_iv, inv_sqrt2))])
    assert len(H_sparse) == n

    # Exact (p^2 - 1) partition into m_orbs = (p^2 - 1) // 6 orbits of size 6
    seen = set()
    orbits = []
    for a in range(p):
        for b in range(p):
            if (a == 0 and b == 0) or (a, b) in seen:
                continue
            orb = set()
            q_pts = [(a, b)]
            while q_pts:
                u, v = q_pts.pop()
                if (u, v) in orb:
                    continue
                orb.add((u, v))
                for M in (negI2, FZ):
                    nu = (M[0][0] * u + M[0][1] * v) % p
                    nv = (M[1][0] * u + M[1][1] * v) % p
                    if (nu, nv) not in orb:
                        q_pts.append((nu, nv))
            assert len(orb) == 6
            seen |= orb
            orbits.append(sorted(orb)[0])
    assert len(seen) == p * p - 1 and len(orbits) == (p * p - 1) // 6

    c0_list = []
    cvec_list = []
    svec_list = []
    for (a, b) in orbits:
        base = (a * b * inv2) % p
        DV0 = [[civ_mul(roots[(base + b * x) % p], V0_cols[j][x]) for x in range(p)] for j in range(r)]
        Dab = [[None] * r for _ in range(r)]
        for i in range(r):
            ui = V0_cols[i]
            for j in range(r):
                dvj = DV0[j]
                acc = (zero_iv, zero_iv)
                for x in range(p):
                    acc = civ_add(acc, civ_mul(civ_conj(ui[(x + a) % p]), dvj[x]))
                Dab[i][j] = acc
        tr_d = (zero_iv, zero_iv)
        for i in range(r):
            tr_d = civ_add(tr_d, Dab[i][i])
        assert iv_abs_ub(tr_d[1]) < 10**16
        c0_list.append(iv_div_pos_int(tr_d[0], r))
        cvec = []
        svec = []
        for entries in H_sparse:
            acc = (zero_iv, zero_iv)
            for (row, col, val) in entries:
                acc = civ_add(acc, civ_mul(val, Dab[col][row]))
            cvec.append(acc[0])
            svec.append(acc[1])
        cvec_list.append(cvec)
        svec_list.append(svec)

    return r, n, len(orbits), gs_err, max_uz3_err, max_orth, max_uzv, H_sparse, c0_list, cvec_list, svec_list


# ==============================================================================
# 5. Certify 4-Cone DPS-PPT Feasibility for a Prime p
# ==============================================================================

def certify_dps_ppt(block_data, D_scale, M0_scale):
    p = block_data["p"]
    phase_tag = block_data["phase_tag"]
    v0_col_idx = block_data["v0_col_idx"]
    L_ub_num = block_data["L_ub_num"]
    L_ub_den = block_data["L_ub_den"]
    M0_upper_int = [int(x) for x in block_data["M0_upper_int"]]
    sel_pairs = [tuple(pair) for pair in block_data["sel_pairs"]]
    B_flat_int = [int(x) for x in block_data["B_flat_int"]]

    r, n, m_orbs, gs_err, uz3_err, orth_err, uzv_err, H_sparse, c0_list, cvec_list, svec_list = build_prime_geometry(
        p, phase_tag, v0_col_idx
    )
    d_mat = n + 1
    m_eq = m_orbs + 1
    zero_iv = iv_from_int(0)
    inv_sqrt2 = iv_div(iv_from_int(1), iv_sqrt(iv_from_int(2)))

    def Q_entry(k, i, j):
        if i == 0 and j == 0:
            return iv_sq(c0_list[k])
        if i == 0:
            return iv_mul(c0_list[k], cvec_list[k][j - 1])
        if j == 0:
            return iv_mul(c0_list[k], cvec_list[k][i - 1])
        return iv_add(iv_mul(cvec_list[k][i - 1], cvec_list[k][j - 1]),
                      iv_mul(svec_list[k][i - 1], svec_list[k][j - 1]))

    M0_int = [[0] * d_mat for _ in range(d_mat)]
    pos = 0
    for i in range(d_mat):
        for j in range(i, d_mat):
            v = M0_upper_int[pos]
            M0_int[i][j] = v
            M0_int[j][i] = v
            pos += 1
    assert M0_int[0][0] == M0_scale

    mu2_ub = iv_from_frac(L_ub_num * L_ub_num, (p * L_ub_den) * (p * L_ub_den))
    r_inf_ub = 0
    for k in range(m_orbs):
        c0, cv, sv = c0_list[k], cvec_list[k], svec_list[k]
        lin_lo, lin_hi = 0, 0
        for i in range(n):
            m0i = M0_int[0][i + 1]
            if m0i > 0:
                lin_lo += cv[i][0] * m0i
                lin_hi += cv[i][1] * m0i
            elif m0i < 0:
                lin_lo += cv[i][1] * m0i
                lin_hi += cv[i][0] * m0i
        lin_iv = iv_mul(iv_mul_int(c0, 2), iv_div_pos_int((lin_lo, lin_hi), M0_scale))
        q_acc = zero_iv
        for i in range(n):
            row_m = M0_int[i + 1]
            mc_lo = mc_hi = ms_lo = ms_hi = 0
            for j in range(n):
                mij = row_m[j + 1]
                if mij > 0:
                    mc_lo += cv[j][0] * mij
                    mc_hi += cv[j][1] * mij
                    ms_lo += sv[j][0] * mij
                    ms_hi += sv[j][1] * mij
                elif mij < 0:
                    mc_lo += cv[j][1] * mij
                    mc_hi += cv[j][0] * mij
                    ms_lo += sv[j][1] * mij
                    ms_hi += sv[j][0] * mij
            q_acc = iv_add(q_acc, iv_add(
                iv_mul(cv[i], iv_div_pos_int((mc_lo, mc_hi), M0_scale)),
                iv_mul(sv[i], iv_div_pos_int((ms_lo, ms_hi), M0_scale)),
            ))
        val_k = iv_add(iv_add(iv_sq(c0), lin_iv), q_acc)
        rk_ub = iv_abs_ub(iv_sub(val_k, mu2_ub))
        if rk_ub > r_inf_ub:
            r_inf_ub = rk_ub

    # Exact m_eq x m_eq Jacobian A_sub
    A_sub = [[zero_iv] * m_eq for _ in range(m_eq)]
    for col_idx, (pi, pj) in enumerate(sel_pairs):
        if pi == 0 and pj == 0:
            A_sub[0][col_idx] = iv_from_int(1)
        for k in range(m_orbs):
            qij = Q_entry(k, pi, pj)
            A_sub[k + 1][col_idx] = qij if pi == pj else iv_mul_int(qij, 2)

    B_norm_inf_int = 0
    theta_ub = 0
    for i in range(m_eq):
        off = i * m_eq
        rs = 0
        for k in range(m_eq):
            bk = B_flat_int[off + k]
            rs += -bk if bk < 0 else bk
        if rs > B_norm_inf_int:
            B_norm_inf_int = rs
        row_err = 0
        for j in range(m_eq):
            acc_lo = acc_hi = 0
            for k in range(m_eq):
                bk = B_flat_int[off + k]
                akj = A_sub[k][j]
                if bk > 0:
                    acc_lo += akj[0] * bk
                    acc_hi += akj[1] * bk
                elif bk < 0:
                    acc_lo += akj[1] * bk
                    acc_hi += akj[0] * bk
            prod_ij = iv_div_pos_int((acc_lo, acc_hi), D_scale)
            diff_ij = iv_sub(iv_from_int(1), prod_ij) if i == j else iv_neg(prod_ij)
            row_err += iv_abs_ub(diff_ij)
        if row_err > theta_ub:
            theta_ub = row_err
    assert theta_ub < SCALE // 1000

    B_norm_iv = iv_from_frac(B_norm_inf_int, D_scale)
    Ainv_norm_ub = iv_div(B_norm_iv, (SCALE - theta_ub, SCALE))[1]
    delta_inf_ub = iv_mul((0, Ainv_norm_ub), (0, r_inf_ub))[1]
    frob_wt = sum(1 if pi == pj else 2 for (pi, pj) in sel_pairs)
    delta_F_ub = iv_mul(iv_sqrt(iv_from_int(frob_wt)), (0, delta_inf_ub))[1]

    M0_shift = [[None] * d_mat for _ in range(d_mat)]
    for i in range(d_mat):
        for j in range(d_mat):
            v = iv_from_frac(M0_int[i][j], M0_scale)
            if i == j:
                v = iv_sub(v, (delta_F_ub, delta_F_ub))
            M0_shift[i][j] = v
    piv_m = iv_cholesky(M0_shift)

    # All 4 degree-2 DPS-PPT cones
    dF_iv = (0, delta_F_ub)
    rho1_ub = iv_mul(dF_iv, inv_sqrt2)[1]
    rho2_ub = iv_add(iv_mul(iv_from_frac(r + 2, r), (0, rho1_ub)), iv_mul_int(dF_iv, n))[1]
    rho3_ub = iv_mul(iv_add(iv_from_int(1), iv_sqrt(iv_from_frac(2, r))), dF_iv)[1]

    inv_r = iv_from_frac(1, r)
    inv_r2 = iv_from_frac(1, r * r)
    L_rho_re = [[zero_iv] * r for _ in range(r)]
    L_rho_im = [[zero_iv] * r for _ in range(r)]
    for a in range(r):
        L_rho_re[a][a] = inv_r
    for i in range(n):
        m0i = M0_int[0][i + 1]
        if m0i == 0:
            continue
        m_iv = iv_from_frac(m0i, M0_scale)
        for (row, col, val) in H_sparse[i]:
            prod = civ_mul_real(val, m_iv)
            L_rho_re[row][col] = iv_add(L_rho_re[row][col], prod[0])
            L_rho_im[row][col] = iv_add(L_rho_im[row][col], prod[1])

    C1_re = [[L_rho_re[a][b] for b in range(r)] for a in range(r)]
    for a in range(r):
        C1_re[a][a] = iv_sub(C1_re[a][a], (rho1_ub, rho1_ub))
    piv_c1 = iv_cholesky(herm_to_real_sym(C1_re, L_rho_im))

    L_rho2_re = [[zero_iv] * r for _ in range(r)]
    L_rho2_im = [[zero_iv] * r for _ in range(r)]
    for a in range(r):
        L_rho2_re[a][a] = inv_r2
    two_over_r = iv_from_frac(2, r)
    for i in range(n):
        m0i = M0_int[0][i + 1]
        if m0i != 0:
            w_iv = iv_mul(two_over_r, iv_from_frac(m0i, M0_scale))
            for (row, col, val) in H_sparse[i]:
                prod = civ_mul_real(val, w_iv)
                L_rho2_re[row][col] = iv_add(L_rho2_re[row][col], prod[0])
                L_rho2_im[row][col] = iv_add(L_rho2_im[row][col], prod[1])
    for i in range(n):
        hi = H_sparse[i]
        row_m = M0_int[i + 1]
        for j in range(n):
            mij = row_m[j + 1]
            if mij == 0:
                continue
            m_iv = iv_from_frac(mij, M0_scale)
            hj = H_sparse[j]
            for (r1, c1, v1) in hi:
                for (r2, c2, v2) in hj:
                    if c1 == r2:
                        prod = civ_mul_real(civ_mul(v1, v2), m_iv)
                        L_rho2_re[r1][c2] = iv_add(L_rho2_re[r1][c2], prod[0])
                        L_rho2_im[r1][c2] = iv_add(L_rho2_im[r1][c2], prod[1])
    C2_re = [[iv_sub(L_rho_re[a][b], L_rho2_re[a][b]) for b in range(r)] for a in range(r)]
    C2_im = [[iv_sub(L_rho_im[a][b], L_rho2_im[a][b]) for b in range(r)] for a in range(r)]
    for a in range(r):
        C2_re[a][a] = iv_sub(C2_re[a][a], (rho2_ub, rho2_ub))
    piv_c2 = iv_cholesky(herm_to_real_sym(C2_re, C2_im))

    rr = r * r
    C3_re = [[zero_iv] * rr for _ in range(rr)]
    C3_im = [[zero_iv] * rr for _ in range(rr)]
    C4_re = [[zero_iv] * rr for _ in range(rr)]
    C4_im = [[zero_iv] * rr for _ in range(rr)]
    diag_base = iv_sub(inv_r2, (rho3_ub, rho3_ub))
    for idx in range(rr):
        C3_re[idx][idx] = diag_base
        C4_re[idx][idx] = diag_base
    S1_re = [[L_rho_re[a][b] for b in range(r)] for a in range(r)]
    S1_im = [[L_rho_im[a][b] for b in range(r)] for a in range(r)]
    for a in range(r):
        S1_re[a][a] = iv_sub(S1_re[a][a], inv_r)
    for a in range(r):
        for b in range(r):
            s_re = iv_mul(S1_re[a][b], inv_r)
            s_im = iv_mul(S1_im[a][b], inv_r)
            for c in range(r):
                i1, j1 = c * r + a, c * r + b
                C3_re[i1][j1] = iv_add(C3_re[i1][j1], s_re)
                C3_im[i1][j1] = iv_add(C3_im[i1][j1], s_im)
                C4_re[j1][i1] = iv_add(C4_re[j1][i1], s_re)
                C4_im[j1][i1] = iv_add(C4_im[j1][i1], s_im)
                i2, j2 = a * r + c, b * r + c
                C3_re[i2][j2] = iv_add(C3_re[i2][j2], s_re)
                C3_im[i2][j2] = iv_add(C3_im[i2][j2], s_im)
                C4_re[i2][j2] = iv_add(C4_re[i2][j2], s_re)
                C4_im[i2][j2] = iv_add(C4_im[i2][j2], s_im)

    acc3_re_lo = [[0] * rr for _ in range(rr)]
    acc3_re_hi = [[0] * rr for _ in range(rr)]
    acc3_im_lo = [[0] * rr for _ in range(rr)]
    acc3_im_hi = [[0] * rr for _ in range(rr)]
    acc4_re_lo = [[0] * rr for _ in range(rr)]
    acc4_re_hi = [[0] * rr for _ in range(rr)]
    acc4_im_lo = [[0] * rr for _ in range(rr)]
    acc4_im_hi = [[0] * rr for _ in range(rr)]
    for i in range(n):
        hi = H_sparse[i]
        row_m = M0_int[i + 1]
        for j in range(n):
            mij = row_m[j + 1]
            if mij == 0:
                continue
            hj = H_sparse[j]
            for (r1, c1, v1) in hi:
                rr1, cc1 = r1 * r, c1 * r
                for (r2, c2, v2) in hj:
                    prod = civ_mul(v1, v2)
                    p_re, p_im = prod[0], prod[1]
                    if mij > 0:
                        re_lo, re_hi = p_re[0] * mij, p_re[1] * mij
                        im_lo, im_hi = p_im[0] * mij, p_im[1] * mij
                    else:
                        re_lo, re_hi = p_re[1] * mij, p_re[0] * mij
                        im_lo, im_hi = p_im[1] * mij, p_im[0] * mij
                    ir3, ic3 = rr1 + r2, cc1 + c2
                    acc3_re_lo[ir3][ic3] += re_lo
                    acc3_re_hi[ir3][ic3] += re_hi
                    acc3_im_lo[ir3][ic3] += im_lo
                    acc3_im_hi[ir3][ic3] += im_hi
                    ir4, ic4 = rr1 + c2, cc1 + r2
                    acc4_re_lo[ir4][ic4] += re_lo
                    acc4_re_hi[ir4][ic4] += re_hi
                    acc4_im_lo[ir4][ic4] += im_lo
                    acc4_im_hi[ir4][ic4] += im_hi
    for a in range(rr):
        for b in range(rr):
            C3_re[a][b] = iv_add(C3_re[a][b], iv_div_pos_int((acc3_re_lo[a][b], acc3_re_hi[a][b]), M0_scale))
            C3_im[a][b] = iv_add(C3_im[a][b], iv_div_pos_int((acc3_im_lo[a][b], acc3_im_hi[a][b]), M0_scale))
            C4_re[a][b] = iv_add(C4_re[a][b], iv_div_pos_int((acc4_re_lo[a][b], acc4_re_hi[a][b]), M0_scale))
            C4_im[a][b] = iv_add(C4_im[a][b], iv_div_pos_int((acc4_im_lo[a][b], acc4_im_hi[a][b]), M0_scale))
    piv_c3 = iv_cholesky(herm_to_real_sym(C3_re, C3_im))
    piv_c4 = iv_cholesky(herm_to_real_sym(C4_re, C4_im))

    print(f"[Theorem 3 | p={p} FULL dim {n}, r={r}, {m_orbs} orbits, L_ub={L_ub_num}/{L_ub_den}]")
    print(f"  Gauss sum err <= {fmt_sci(gs_err)}, ||U_Z^3-I|| <= {fmt_sci(uz3_err)}, ||V0^H V0-I|| <= {fmt_sci(orth_err)}")
    print(f"  Neumann ({m_eq}x{m_eq}): ||A^-1||_inf <= {fmt_scaled(Ainv_norm_ub, 6)}, theta_ub <= {fmt_sci(theta_ub)}, ||Delta||_F <= {fmt_sci(delta_F_ub)}")
    print(f"  M0-shift ({d_mat}x{d_mat}) piv^2 >= {fmt_sci(piv_m)}")
    print(f"  4 DPS-PPT cones: rho({2*r}x{2*r}) >= {fmt_sci(piv_c1)}, rho-rho^2 >= {fmt_sci(piv_c2)}, "
          f"rho(x)rho({2*rr}x{2*rr}) >= {fmt_sci(piv_c3)}, rho(x)rho^T >= {fmt_sci(piv_c4)}")
    return r, n, m_orbs, H_sparse, c0_list, cvec_list, svec_list


# ==============================================================================
# 6. Main Verification Pipeline
# ==============================================================================

def main():
    raw_json = zlib.decompress(base64.b64decode(PAYLOAD_B64))
    payload_sha = hashlib.sha256(raw_json).hexdigest()
    data = json.loads(raw_json.decode("utf-8"))

    D_scale = data["D_scale"]
    M0_scale = data["M0_scale"]
    X0_scale = data["X0_scale"]
    T_scale = data["T_scale"]

    print("=" * 78)
    print("ROUND 437 ZERO-FLOAT ZERO-TRUEDIV INTERVAL VERIFIER (SCALE S = 10^40)")
    print("Targets: (1) Equation-count dichotomy; (2) Exact Mixed Equiangular State in D++(V_0(7));")
    print("         (3) 4-Cone DPS-PPT Feasibility on FULL D(V_0(7)) & D(V_0(13))")
    print(f"Payload SHA-256: {payload_sha}")
    print("=" * 78)

    # ------------------------------------------------------------------
    # Theorem 1: Exact Equation-count dichotomy across Primes p = 1 mod 3
    # ------------------------------------------------------------------
    for p_chk, exp_ex in [(7, 1), (13, -3), (19, -11), (31, -39)]:
        r_chk = (p_chk + 2) // 3
        n_chk = r_chk * r_chk - 1
        m_chk = (p_chk * p_chk - 1) // 6
        ex = n_chk - (m_chk - 1)
        assert 18 * ex == (-p_chk * p_chk + 8 * p_chk + 11)
        assert ex == exp_ex
    # For all p >= 13: -p^2 + 8p + 11 = -(p - 4)^2 + 27 <= -9^2 + 27 = -54 < 0
    assert -13 * 13 + 8 * 13 + 11 == -54
    print("[Theorem 1] Equation-count excess n(p)-(m(p)-1) = (-p^2+8p+11)/18 verified: "
          "p=7 (+1), p=13 (-3), p=19 (-11), p=31 (-39); >0 iff p=7.")

    # ------------------------------------------------------------------
    # Theorem 3 (p=7 & p=13 4-Cone DPS-PPT Feasibility) + reuse p=7 geometry
    # ------------------------------------------------------------------
    r7, n7, m7, H7, c0_7, cvec_7, svec_7 = certify_dps_ppt(data["p7_dps"], D_scale, M0_scale)
    certify_dps_ppt(data["p13_dps"], D_scale, M0_scale)

    # ------------------------------------------------------------------
    # Theorem 2: Exact 8x8 Newton-Kantorovich Certification of rho* in D++(V_0(7))
    # ------------------------------------------------------------------
    nk = data["p7_nk"]
    x0_int = [int(v) for v in nk["x0_int"]]
    t_int = [int(v) for v in nk["t_int"]]
    B_nk_int = [int(v) for v in nk["B_nk_flat_int"]]
    zero_iv = iv_from_int(0)
    x0_iv = [iv_from_frac(v, X0_scale) for v in x0_int]
    t_iv = [iv_from_frac(v, T_scale) for v in t_int]

    # Build f_k(x) = c0^2 + 2 c0 c^T x + x^T (c c^T + s s^T) x and d_k = f_k - (1/8) sum_j f_j
    f_c = [iv_sq(c0_7[k]) for k in range(8)]
    f_l = [[iv_mul(iv_mul_int(c0_7[k], 2), cvec_7[k][i]) for i in range(8)] for k in range(8)]
    f_Q = [
        [
            [iv_add(iv_mul(cvec_7[k][i], cvec_7[k][j]), iv_mul(svec_7[k][i], svec_7[k][j])) for j in range(8)]
            for i in range(8)
        ]
        for k in range(8)
    ]

    avg_c = zero_iv
    avg_l = [zero_iv] * 8
    avg_Q = [[zero_iv] * 8 for _ in range(8)]
    for k in range(8):
        avg_c = iv_add(avg_c, f_c[k])
        for i in range(8):
            avg_l[i] = iv_add(avg_l[i], f_l[k][i])
            for j in range(8):
                avg_Q[i][j] = iv_add(avg_Q[i][j], f_Q[k][i][j])
    avg_c = iv_div_pos_int(avg_c, 8)
    avg_l = [iv_div_pos_int(avg_l[i], 8) for i in range(8)]
    avg_Q = [[iv_div_pos_int(avg_Q[i][j], 8) for j in range(8)] for i in range(8)]

    d_c = [iv_sub(f_c[k], avg_c) for k in range(7)]
    d_l = [[iv_sub(f_l[k][i], avg_l[i]) for i in range(8)] for k in range(7)]
    d_Q = [[[iv_sub(f_Q[k][i][j], avg_Q[i][j]) for j in range(8)] for i in range(8)] for k in range(7)]

    # Evaluate F(x0) (8-vector) and DF(x0) (8x8 matrix)
    F0 = []
    DF0 = []
    L_DF_ub = 0
    for k in range(7):
        # F0[k] = d_c[k] + d_l[k] . x0 + x0^T d_Q[k] x0
        val = d_c[k]
        row_j = []
        row_lip = 0
        for i in range(8):
            val = iv_add(val, iv_mul(d_l[k][i], x0_iv[i]))
            qxi = zero_iv
            rsum_q = 0
            for j in range(8):
                qij = d_Q[k][i][j]
                qxi = iv_add(qxi, iv_mul(qij, x0_iv[j]))
                rsum_q += iv_abs_ub(qij)
            val = iv_add(val, iv_mul(x0_iv[i], qxi))
            row_j.append(iv_add(d_l[k][i], iv_mul_int(qxi, 2)))
            row_lip += 2 * rsum_q
        F0.append(val)
        DF0.append(row_j)
        if row_lip > L_DF_ub:
            L_DF_ub = row_lip
    F0.append(zero_iv)  # t^T (x0 - x0) = 0 identically!
    DF0.append(t_iv)

    # Verify ||I_8 - B_nk * DF0||_inf <= theta_nk < 10^-3 via Neumann series
    B_nk_inf_int = 0
    theta_nk = 0
    for i in range(8):
        off = i * 8
        rs = 0
        for k in range(8):
            bk = B_nk_int[off + k]
            rs += -bk if bk < 0 else bk
        if rs > B_nk_inf_int:
            B_nk_inf_int = rs
        row_err = 0
        for j in range(8):
            acc_lo = acc_hi = 0
            for k in range(8):
                bk = B_nk_int[off + k]
                akj = DF0[k][j]
                if bk > 0:
                    acc_lo += akj[0] * bk
                    acc_hi += akj[1] * bk
                elif bk < 0:
                    acc_lo += akj[1] * bk
                    acc_hi += akj[0] * bk
            prod_ij = iv_div_pos_int((acc_lo, acc_hi), D_scale)
            diff_ij = iv_sub(iv_from_int(1), prod_ij) if i == j else iv_neg(prod_ij)
            row_err += iv_abs_ub(diff_ij)
        if row_err > theta_nk:
            theta_nk = row_err
    assert theta_nk < SCALE // 1000

    # Certified beta = ||DF0^-1||_inf <= ||B_nk||_inf / (1 - theta_nk)
    B_nk_norm_iv = iv_from_frac(B_nk_inf_int, D_scale)
    one_minus_th = (SCALE - theta_nk, SCALE)
    beta_ub = iv_div(B_nk_norm_iv, one_minus_th)[1]

    # Certified eta = ||DF0^-1 F(x0)||_inf <= ||B_nk F(x0)||_inf / (1 - theta_nk)
    BF0_inf_ub = 0
    for i in range(8):
        off = i * 8
        acc_lo = acc_hi = 0
        for k in range(8):
            bk = B_nk_int[off + k]
            fk = F0[k]
            if bk > 0:
                acc_lo += fk[0] * bk
                acc_hi += fk[1] * bk
            elif bk < 0:
                acc_lo += fk[1] * bk
                acc_hi += fk[0] * bk
        v = iv_abs_ub(iv_div_pos_int((acc_lo, acc_hi), D_scale))
        if v > BF0_inf_ub:
            BF0_inf_ub = v
    eta_ub = iv_div((0, BF0_inf_ub), one_minus_th)[1]

    assert beta_ub <= 630*SCALE
    assert L_DF_ub <= 11*SCALE
    assert eta_ub <= 6*SCALE//10**15
    # Kantorovich contraction parameter h = beta * L_DF * eta < 1/2
    h_ub = iv_mul(iv_mul((0, beta_ub), (0, L_DF_ub)), (0, eta_ub))[1]
    assert h_ub < SCALE // 1000000000, f"Kantorovich h too large: {fmt_sci(h_ub)}"
    # Unique exact root x* exists in ||x* - x0||_inf <= r_star := 2 * eta_ub!
    r_star_ub = 2 * eta_ub
    r_star_2_ub = iv_mul(iv_sqrt(iv_from_int(8)), (0, r_star_ub))[1]

    # Certify strict positive definiteness of rho(x*) with lambda_min(rho(x*)) > 0.1462 > 0!
    rho0_re = [[zero_iv] * 3 for _ in range(3)]
    rho0_im = [[zero_iv] * 3 for _ in range(3)]
    inv_3 = iv_from_frac(1, 3)
    for a in range(3):
        rho0_re[a][a] = inv_3
    for i in range(8):
        for (row, col, val) in H7[i]:
            prod = civ_mul_real(val, x0_iv[i])
            rho0_re[row][col] = iv_add(rho0_re[row][col], prod[0])
            rho0_im[row][col] = iv_add(rho0_im[row][col], prod[1])
    margin_shift = iv_add(iv_from_frac(1462, 10000), (r_star_2_ub, r_star_2_ub))
    rho_shifted_re = [[rho0_re[a][b] for b in range(3)] for a in range(3)]
    for a in range(3):
        rho_shifted_re[a][a] = iv_sub(rho_shifted_re[a][a], margin_shift)
    piv_rho_star = iv_cholesky(herm_to_real_sym(rho_shifted_re, rho0_im))

    # Certify exact enclosure of L(rho*) = 7 * sqrt((7*(1/3 + ||x*||_2^2) - 1) / 48)
    # Build interval box for x* = x0 +/- r_star_ub
    norm2_xstar = zero_iv
    for i in range(8):
        xi_box = (x0_iv[i][0] - r_star_ub, x0_iv[i][1] + r_star_ub)
        norm2_xstar = iv_add(norm2_xstar, iv_sq(xi_box))
    # L(rho*)^2 = 49 * (4/3 + 7 * ||x*||_2^2) / 48
    L2_star = iv_div_pos_int(
        iv_mul_int(iv_add(iv_from_frac(4, 3), iv_mul_int(norm2_xstar, 7)), 49),
        48,
    )
    L_star = iv_sqrt(L2_star)
    # Assert 1.347793 < L(rho*) < 1.347795 < sqrt(3)
    assert L_star[0] > iv_from_frac(1347793, 1000000)[1]
    assert L_star[1] < iv_from_frac(1347795, 1000000)[0]
    assert 1347795 * 1347795 < 3 * 1000000 * 1000000

    print("[Theorem 2 | p=7 GENUINE MIXED EQUIANGULAR QUANTUM STATE rho* in D_{++}(V_0(7))]")
    print(f"  8x8 Newton-Kantorovich: beta <= {fmt_scaled(beta_ub, 4)}, L_DF <= {fmt_scaled(L_DF_ub, 6)}, "
          f"eta <= {fmt_sci(eta_ub)}, h <= {fmt_sci(h_ub)} << 0.5")
    print(f"  Root radius ||x* - x0||_inf <= {fmt_sci(r_star_ub)}, ||rho* - rho0||_F <= {fmt_sci(r_star_2_ub)}")
    print(f"  Strict PD certified: rho(x*) - 0.1462 I_3 > 0 (6x6 Cholesky piv^2 >= {fmt_sci(piv_rho_star)})")
    print(f"  Rounded display endpoints of the enclosure L(rho*): [{fmt_scaled(L_star[0], 10)}, {fmt_scaled(L_star[1], 10)}]; rigorous interval lies in (1.347793, 1.347795) < sqrt(3)")
    print("=" * 78)
    print("ALL ROUND 437 THEOREMS CERTIFIED IN ZERO-FLOAT ZERO-TRUEDIV S=10^40 INTERVALS!")
    print("  1.347560 <= L_2^SDP(7) <= L_2^{SDP,DPS-PPT}(7) <= 1.347570 < 1.347700")
    print("           <= L_eq(7; Herm_1(V_0(7))) <= L_eq(7; D(V_0(7))) <= 1.347795 < sqrt(3)")
    print("  1.582800 <= L_2^SDP(13) <= L_2^{SDP,DPS-PPT}(13) <= 1.582900 < sqrt(3) < 1.790000 < L_eq(13; D(V_0(13)))")
    print("=" * 78)


if __name__ == "__main__":
    main()
