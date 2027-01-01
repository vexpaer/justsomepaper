#!/usr/bin/env python3
"""
Standalone Zero-Float Outward-Rounded Interval Arithmetic Verifier for Round 434.
Proves unconditionally (with zero floating-point arithmetic, zero external libraries,
true outward-rounded integer intervals at scale S = 10^40, exact F_31 Gauss sums,
exact 33-coordinate Neumann inverse bounds, and exact 1x1 single-hit zero-residual
polynomial identity absorption) on the 11-dimensional canonical Zauner eigenspace
V_0(31) subset C^31 (the third prime in the L_17 family p = 7, 19, 31):

  1) Order-10 parity-even + order-5 symmetry sector Herm_1(V_0(31))^{T_31} (dim 12):
       - Dual t=2 LB: L_2^SDP(31; Herm_1(V_0(31))^{T_31}) >= 1.701300
       - Pure Global Degree-4 Positivstellensatz (100% single-hit over 1,444/1,444
         J-invariant monomials, blocks 79x79 and 12x12):
           E_eq(Herm_1(V_0(31))^{T_31}) = empty  (L_eq = +infinity!)
         No unit-trace Hermitian operator in this sector (PSD or not, at any L > 0)
         can satisfy the Weyl-Heisenberg equiangularity equations.

  2) Canonical order-5 symmetry sector Herm_1(V_0(31))^{T_31^2} (dim 24):
       1.689250 <= L_2^SDP(31; Herm_1(V_0(31))^{T_31^2}) <= 1.689350 < sqrt(3).
     Establishes a tight width-10^-4 two-sided bracket for L_2^SDP strictly below
     the canonical benchmark sqrt(3) via dual strict PD + 33-coordinate Neumann
     inverse primal feasibility certification.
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
C_POS_I = ((0, 0), (SCALE, SCALE))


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
# 3. Linear Algebra Helpers (Interval & Exact Integer Cholesky / Fraction Inv)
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


def rmat_vec(A, v):
    n = len(A)
    out = [(0, 0)] * n
    for i in range(n):
        Ai = A[i]
        s = (0, 0)
        for j in range(n):
            if v[j] != (0, 0) and Ai[j] != (0, 0):
                s = iv_add(s, iv_mul(Ai[j], v[j]))
        out[i] = s
    return out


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


def exact_frac_invert(A_frac):
    """Exact Gauss-Jordan inversion over Q (Fraction)."""
    n = len(A_frac)
    M = [list(A_frac[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        assert piv is not None, f"Singular matrix at col {col}"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def unpack_sym_int(flat_strs, n):
    M = [[0] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i + 1):
            v = int(flat_strs[idx])
            M[i][j] = M[j][i] = v
            idx += 1
    return M


def mul_mon(m1, m2):
    return tuple(sorted(m1 + m2))


# ==============================================================================
# 4. Embedded Canonical Integer Payload (zlib + base64)
# ==============================================================================
PAYLOAD_B64 = (
    "eNq0vdvOLklupncrhXVcP5Cxj5jjAXziOxAGBY3UMGS3egS1ZsaG4Hs3HzJIRhuGYRuwGuquWlz5ZcaOwc3Ll//+619+/Yff"
    "Wvn9t1//Kv9Q+If/+Mdf/+Hv//wn+ddf5Xv+75fI/tv3xz/8lz//8U//+L+K+O++33+TB+rvv7Xff+u//zZ+/23+/tv6/bfz"
    "u/5Srf9JHtG//5d//Kd/+NNf/6hdHvv3X+X38n/3+LZf0KfL7z/6d8vHv/3cJwuPylNFHqvy/03+vbX7N37+r378/Kf/XaR/"
    "/af/6S/3K/7u70Rc5JH/P/73R//hx//k//U//Px/+SeG/z//8a9/+pe//j+Y3M+WqNScyCJ/p8hfKvK3ivy1In+vyt+rupTy"
    "//L3qvydKn+nyt+p8nfquZPPh/z6t/LHP/7Xv/+zrvH/+Mef//Mff/mv/8yuWl9pn/wt+8N//NNf+EPbVPKH/50//Ke//Btf"
    "/auMWfYp63x7sOHKOafVOr+vT/33r39ThO2cxb/Xukcto/Xa9e+PuecYve6tf/2niHzNtcaZ2/6gTPk7rZczm/1BH+uUUdfe"
    "Vd/Q5tfO/Mpnf6H07/S15ZN2t3+XX/jmLu3YG/uSL6irHX3Bql8pPFH089rse/Rz9tC//LPPaPILZdi/T3mqjDJb0+Mlg6ij"
    "z1L26vfj+vnGrmOvai/bW0YwZ3V5m6WfOVfR95VaVz+17zN1en7mt0ZvMiHN5ENms5y+e7MfqL23IxPUjs3v/+kFTeR7zfqd"
    "dfj3s1ZZu4/v03/tszaZ2SX/bZ+z5F9lrXez4f+cUY8sfR2mPn6OrK2sXJMx2gPnq/Vrc329/NIjKnvoT//8L//2v+km+vPf"
    "//Mff/rLv/3rP/1J9zSb+tOvHrJ91unypMzmLw6B7fdfVWa6fPVbu40lW+KKqr58yWun/PmSGTouajpt66tn7CN7q5Zvuawz"
    "I22XOtoYX/tqC9HQ2ZWNInMp79ryeHHZZB/IruoyrjnalOG7aPGNH7Ow5lh17h6fv/lF2WlsLZl0Gd2Jxw6TvWVaW6uj8gM5"
    "amZEhrRl5ZeuzImPVH2uf1bl18osIx9rOv9jldOObDqZODkhLmTgZfJYW99pu8fYig68yKQcGeGQDdFbCqc+N1n2WeWjyo4l"
    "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"
    "NOIpCRwyEPmin/4/z/LWzg=="
)


def main():
    raw = zlib.decompress(base64.b64decode(PAYLOAD_B64))
    pl = json.loads(raw.decode("utf-8"))
    pl_sha = hashlib.sha256(raw).hexdigest()
    self_sha = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()

    p = pl["p"]
    r = pl["r"]
    D_scale = int(pl["D_scale"])
    assert p == 31 and r == 11 and SCALE % D_scale == 0
    fac_D = SCALE // D_scale
    inv2 = pow(2, -1, p)  # 16

    print(f"Round 434 Zero-Float Verifier (p={p}, r={r}, SCALE=10^40)")
    print(f"Verifier SHA-256: {self_sha}")
    print(f"Payload  SHA-256: {pl_sha}")

    # ------------------------------------------------------------------
    # Step A: Exact F_31 Algebra, Quadratic Gauss Sums & Orbit Structure
    # ------------------------------------------------------------------
    FZ = ((0, 30), (1, 30))
    FT = ((3, 22), (9, 25))
    FJ = ((0, 1), (1, 0))

    def mat_mul_mod(A, B):
        return (
            ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p),
            ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p),
        )

    def mat_pow_mod(A, e):
        R = ((1, 0), (0, 1))
        for _ in range(e):
            R = mat_mul_mod(R, A)
        return R

    def legendre(a, q):
        v = pow(a % q, (q - 1) // 2, q)
        return -1 if v == q - 1 else v

    # Exact SL_2(F_31) relations
    assert (FZ[0][0] * FZ[1][1] - FZ[0][1] * FZ[1][0]) % p == 1
    assert (FT[0][0] * FT[1][1] - FT[0][1] * FT[1][0]) % p == 1
    assert mat_pow_mod(FZ, 3) == ((1, 0), (0, 1))
    assert mat_mul_mod(FT, FZ) == mat_mul_mod(FZ, FT)
    assert mat_pow_mod(FT, 30) == ((1, 0), (0, 1))
    assert mat_pow_mod(FT, 15) == ((30, 0), (0, 30))
    FT2 = mat_mul_mod(FT, FT)
    FT5 = mat_pow_mod(FT, 5)
    neg_FZ = ((-FZ[0][0]) % p, (-FZ[0][1]) % p), ((-FZ[1][0]) % p, (-FZ[1][1]) % p)
    assert FT5 == neg_FZ, f"Expected F_T^5 = -F_Z (mod 31), got {FT5}"

    # Exact F_31 quadratic Gauss-sum proof of (U_Z_raw)^3 = +i I_31 and rank(P_0) = 11:
    #   inv2 = 16, b = 30 = -1 => inv_b = 30 = -1, a = 0, d = 30 = -1.
    #   Exponent in (U_Z_raw)_{x,y}: inv2 * inv_b * (d*x^2 - 2*x*y) = 16*x^2 + x*y (mod 31).
    #   In (U_Z_raw)^2_{x,z} = (1/31) omega^(16 x^2) sum_y omega^(16 y^2 + (x+z) y):
    #     16 y^2 + (x+z) y = 16 (y + x + z)^2 - 16 (x+z)^2 (mod 31) since 2*16 = 32 = 1 (mod 31).
    #     Since p = 31 == 3 (mod 4), g(31) = +i sqrt(31) and (16/31) = (4^2/31) = +1.
    #     Hence (U_Z_raw)^2_{x,z} = (+i / sqrt(31)) omega^(-16 z^2 - x z).
    #   Then (U_Z_raw)^3_{x,w} = (+i / 31) sum_z omega^((w - x) z) = +i delta_{x,w}.
    #   Therefore U_Z := (+i) * U_Z_raw satisfies (U_Z)^3 = (+i)^3 * (+i) I_31 = +I_31!
    #   Exact trace of P_0 = (I + U_Z + U_Z^2)/3:
    #     Tr(U_Z_raw) = (1/sqrt(31)) sum_x omega^(17 x^2) = (17/31) * g(31) / sqrt(31) = (-1) * (+i) = -i.
    #     => Tr(U_Z) = (+i) * (-i) = +1, Tr(U_Z^2) = conj(Tr(U_Z)) = +1.
    #     => rank(P_0) = Tr(P_0) = (31 + 1 + 1) / 3 = 11 EXACTLY!
    assert (inv2 * 30 * 30) % p == 16 and (inv2 * 30 * (-2)) % p == 1
    assert legendre(16, p) == 1
    assert (16 + 1) % p == 17 and legendre(17, p) == -1
    assert (p + 1 + 1) == 3 * r  # rank(P_0) = 11

    # Exact orbit partitions: 160 <-I, FZ>-orbits -> 32 T^2-orbits -> 31 J-orbits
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
    assert len(orbs) == 160 and all(len(o) == 6 for o in orbs)
    pt2orb = {pt: idx for idx, orb in enumerate(orbs) for pt in orb}

    seen_o = set()
    t2_orbs = []
    for o in range(160):
        if o in seen_o:
            continue
        cur_s = set()
        pt0 = orbs[o][0]
        for tp in range(5):
            M = mat_pow_mod(FT2, tp)
            pt1 = ((M[0][0] * pt0[0] + M[0][1] * pt0[1]) % p, (M[1][0] * pt0[0] + M[1][1] * pt0[1]) % p)
            cur_s.add(pt2orb[pt1])
        seen_o |= cur_s
        t2_orbs.append(sorted(cur_s))
    assert len(t2_orbs) == 32 and all(len(og) == 5 for og in t2_orbs)
    orb2t2 = {o: idx for idx, og in enumerate(t2_orbs) for o in og}
    j_perm = []
    for og in t2_orbs:
        pt0 = orbs[og[0]][0]
        ptJ = ((FJ[0][0] * pt0[0] + FJ[0][1] * pt0[1]) % p, (FJ[1][0] * pt0[0] + FJ[1][1] * pt0[1]) % p)
        j_perm.append(orb2t2[pt2orb[ptJ]])
    j_reps = pl["j_reps"]
    assert len(j_reps) == 31
    print("STEP A PASS: Exact F_31 Gauss sums ((U_Z)^3 = I_31, rank(P_0) = 11), F_T^5 = -F_Z (mod 31), & orbits (160 -> 32 -> 31) verified.")

    # ------------------------------------------------------------------
    # Step B: Outward-Rounded Interval Construction of V_0(31) and B_24
    # ------------------------------------------------------------------
    pi_iv = iv_pi()
    two_pi_iv = iv_mul_int(pi_iv, 2)
    omega = [C_ONE] + [iv_cos_sin(iv_div_int(iv_mul_int(two_pi_iv, k), p)) for k in range(1, p)]
    inv_sqrt31 = iv_inv(iv_sqrt(iv_from_int(p)))
    inv_sqrt2 = iv_inv(iv_sqrt(iv_from_int(2)))

    def build_cl_iv(F):
        a, b, c, d = F[0][0] % p, F[0][1] % p, F[1][0] % p, F[1][1] % p
        inv_b = pow(b, -1, p)
        M = [[C_ZERO] * p for _ in range(p)]
        for x in range(p):
            for y in range(p):
                ek = (inv2 * inv_b * (d * x * x - 2 * x * y + a * y * y)) % p
                M[x][y] = civ_scale_iv(omega[ek], inv_sqrt31)
        return M

    U_Z_raw = build_cl_iv(FZ)
    U_Z = [[civ_mul(C_POS_I, U_Z_raw[i][j]) for j in range(p)] for i in range(p)]
    U_T = build_cl_iv(FT)
    U_J = build_cl_iv([[0, 30], [1, 0]])
    U_Z2 = cmat_mul(U_Z, U_Z)
    P0 = [[C_ZERO] * p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            s = civ_add(U_Z[i][j], U_Z2[i][j])
            if i == j:
                s = civ_add(s, C_ONE)
            P0[i][j] = civ_div_int(s, 3)

    # Deterministic Gram-Schmidt on canonical columns v0_col_idx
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

    # Verify V0^dag V0 encloses I_11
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

    # Exact dimension guards: real conjugation trace is |Tr U|^2 - 1.
    # The antilinear metaplectic reflection on V0 reverses T and squares to I.
    # Its transpose-conjugation action composed with T^k has trace r-1 on Herm_0.
    assert len({mat_pow_mod(FT,i) for i in range(30)}) == 30
    assert mat_mul_mod(mat_mul_mod(FJ,FZ),FJ) == mat_pow_mod(FZ,2)
    assert mat_mul_mod(mat_mul_mod(FJ,FT),FJ) == mat_pow_mod(FT,29)
    assert all(j_perm[j_perm[i]] == i for i in range(32))
    assert {min(i,j_perm[i]) for i in range(32)} == set(j_reps)
    ident = [[C_ONE if i==j else C_ZERO for j in range(r)] for i in range(r)]
    tr = []
    U = ident
    for k in range(10):
        t = C_ZERO
        for j in range(r): t = civ_add(t,U[j][j])
        tr.append(iv_sub(iv_add(iv_sqr(t[0]),iv_sqr(t[1])),iv_from_int(1)))
        U = cmat_mul(U, UT_V0)
    for sp,sj,expected in [(1,1,11),(1,-1,1),(-1,1,6),(-1,-1,6)]:
        total=(0,0)
        for k in range(5):
            total=iv_add(total,iv_add(tr[2*k],iv_mul_int(tr[(2*k+5)%10],sp)))
            total=iv_add(total,iv_from_int(sj*(1+sp)*(r-1)))
        rank=iv_div_int(total,20)
        assert (expected-1)*SCALE < rank[0] <= expected*SCALE <= rank[1] < (expected+1)*SCALE
    print("Exact projector trace rank guards PASS: 11, 1, 6, 6.")
    # Standard orthonormal basis H_std of Herm_0(C^11) (dim 120) stored sparsely
    H_std_sparse = []
    for k in range(1, r):
        inv_n = iv_inv(iv_sqrt(iv_from_int(k * (k + 1))))
        entries = [(i, i, (inv_n, (0, 0))) for i in range(k)]
        entries.append((k, k, (iv_mul_int(inv_n, -k), (0, 0))))
        H_std_sparse.append(entries)
    for a in range(r):
        for b in range(a + 1, r):
            H_std_sparse.append([(a, b, (inv_sqrt2, (0, 0))), (b, a, (inv_sqrt2, (0, 0)))])
            H_std_sparse.append([(a, b, ((0, 0), iv_neg(inv_sqrt2))), (b, a, ((0, 0), inv_sqrt2))])
    assert len(H_std_sparse) == 120

    def conj_sparse(U, Ud, entries, do_conj=False):
        # Compute U * H * Ud where H is given by sparse (u, v, val)
        # First compute W = U * H (r x r)
        W = [[C_ZERO] * r for _ in range(r)]
        for u, v, val in entries:
            val_use = civ_conj(val) if do_conj else val
            for x in range(r):
                W[x][v] = civ_add(W[x][v], civ_mul(U[x][u], val_use))
        return cmat_mul(W, Ud)

    R_T = [[(0, 0)] * 120 for _ in range(120)]
    R_J = [[(0, 0)] * 120 for _ in range(120)]
    for j in range(120):
        MT = conj_sparse(UT_V0, UT_V0_dag, H_std_sparse[j], do_conj=False)
        MJ = conj_sparse(UJ_V0, UJ_V0_dag, H_std_sparse[j], do_conj=True)
        for i in range(120):
            sT = (0, 0)
            sJ = (0, 0)
            for u, v, val in H_std_sparse[i]:
                sT = iv_add(sT, civ_mul(val, MT[v][u])[0])
                sJ = iv_add(sJ, civ_mul(val, MJ[v][u])[0])
            R_T[i][j] = sT
            R_J[i][j] = sJ

    def apply_P_ss_to_e(col_j, sp_, sj_):
        # Compute P_T2 * 0.5(I + sp_*R_P) * 0.5(I + sj_*R_J) * e_{col_j}
        # Step 1: v1 = 0.5 * (e_{col_j} + sj_ * R_J[:, col_j])
        v1 = []
        for i in range(120):
            base = iv_from_int(1) if i == col_j else (0, 0)
            v1.append(iv_div_int(iv_add(base, iv_mul_int(R_J[i][col_j], sj_)), 2))
        # Step 2: v_pow = R_T^5 * v1; v2 = 0.5 * (v1 + sp_ * v_pow)
        vt = v1
        for _ in range(5):
            vt = rmat_vec(R_T, vt)
        v2 = [iv_div_int(iv_add(v1[i], iv_mul_int(vt[i], sp_)), 2) for i in range(120)]
        # Step 3: v3 = (1/5) * sum_{k=0}^4 R_T^{2k} * v2
        acc = list(v2)
        cur = v2
        for _ in range(4):
            cur = rmat_vec(R_T, rmat_vec(R_T, cur))
            acc = [iv_add(acc[i], cur[i]) for i in range(120)]
        return [iv_div_int(acc[i], 5) for i in range(120)]

    B24_cols = []
    signs_24 = [tuple(x) for x in pl["signs_24"]]
    for key_str, (sp_, sj_) in [("1,1", (1, 1)), ("1,-1", (1, -1)), ("-1,1", (-1, 1)), ("-1,-1", (-1, -1))]:
        cs = []
        for col_j in pl["col_indices_24"][key_str]:
            v = apply_P_ss_to_e(col_j, sp_, sj_)
            for u in cs:
                ip = (0, 0)
                for i in range(120):
                    ip = iv_add(ip, iv_mul(u[i], v[i]))
                for i in range(120):
                    v[i] = iv_sub(v[i], iv_mul(ip, u[i]))
            n2 = (0, 0)
            for i in range(120):
                n2 = iv_add(n2, iv_sqr(v[i]))
            inv_n = iv_inv(iv_sqrt(n2))
            cs.append([iv_mul(v[i], inv_n) for i in range(120)])
        B24_cols.extend(cs)
    assert len(B24_cols) == 24

    # Verify B_24^T B_24 encloses I_24
    for a in range(24):
        for b in range(a, 24):
            ip = (0, 0)
            for i in range(120):
                ip = iv_add(ip, iv_mul(B24_cols[a][i], B24_cols[b][i]))
            t_val = SCALE if a == b else 0
            assert ip[0] <= t_val <= ip[1]

    # Build H_24 = [sum B_24[i, j] H_std[i]]
    H_24 = []
    for j in range(24):
        M = [[C_ZERO] * r for _ in range(r)]
        bj = B24_cols[j]
        for t in range(120):
            bt = bj[t]
            for u, v, val in H_std_sparse[t]:
                M[u][v] = civ_add(M[u][v], civ_scale_iv(val, bt))
        H_24.append(M)

    max_b_wid = max(B24_cols[j][i][1] - B24_cols[j][i][0] for j in range(24) for i in range(120))
    print(f"STEP B PASS: Outward interval V_0(31) & (P,J)-adapted B_24 built (max B_24 width = {max_b_wid} / 10^40).")

    # ------------------------------------------------------------------
    # Step C: Outward-Rounded Interval Orbit Matrices Qt_k (25x25 & 13x13) and Quadratics
    # ------------------------------------------------------------------
    Qts_24 = []
    Qts_12 = []
    q_all_12 = []
    for og in t2_orbs:
        a_orb, b_orb = orbs[og[0]][0]
        base = (a_orb * b_orb * inv2) % p
        # Sparse D_mat(a_orb, b_orb) @ V0 (31 x 11)
        DV0 = [[C_ZERO] * r for _ in range(p)]
        for x in range(p):
            ph = omega[(base + b_orb * x) % p]
            row_dst = (x + a_orb) % p
            Vx = V0[x]
            DV0[row_dst] = [civ_mul(ph, Vx[col]) for col in range(r)]
        Du = cmat_mul(V0_dag, DV0)

        tr_Du = C_ZERO
        for i in range(r):
            tr_Du = civ_add(tr_Du, Du[i][i])
        c0 = civ_div_int(tr_Du, r)
        a_vec = []
        for j in range(24):
            s = C_ZERO
            Hj = H_24[j]
            for u in range(r):
                for v in range(r):
                    s = civ_add(s, civ_mul(Hj[u][v], Du[v][u]))
            a_vec.append(s)
        cr, ci = c0[0], c0[1]
        d_iv = iv_add(iv_sqr(cr), iv_sqr(ci))
        l_vec = [iv_add(iv_mul(cr, a_vec[i][0]), iv_mul(ci, a_vec[i][1])) for i in range(24)]
        Q_mat = [[iv_add(iv_mul(a_vec[i][0], a_vec[j][0]), iv_mul(a_vec[i][1], a_vec[j][1])) for j in range(24)] for i in range(24)]

        Qt24 = [[(0, 0)] * 25 for _ in range(25)]
        Qt24[0][0] = d_iv
        for i in range(24):
            Qt24[0][i + 1] = Qt24[i + 1][0] = l_vec[i]
            for j in range(24):
                Qt24[i + 1][j + 1] = Q_mat[i][j]
        Qts_24.append(Qt24)
        Qts_12.append([row[:13] for row in Qt24[:13]])

        pd12 = {(): d_iv}
        for i in range(12):
            pd12[(i,)] = iv_mul_int(l_vec[i], 2)
        for i in range(12):
            pd12[(i, i)] = Q_mat[i][i]
            for j in range(i + 1, 12):
                pd12[(i, j)] = iv_mul_int(Q_mat[i][j], 2)
        q_all_12.append(pd12)

    max_qt_wid = max(Qt[i][j][1] - Qt[i][j][0] for Qt in Qts_24 for i in range(25) for j in range(25))
    print(f"STEP C PASS: Outward interval Qt_k built (max Qt width = {max_qt_wid} / 10^40).")

    # ------------------------------------------------------------------
    # Helper: Verify t=2 Dual Lower Bound (Outward Interval Cholesky)
    # ------------------------------------------------------------------
    def verify_t2_dual_lb(Qts, n_dim, br, tag):
        n = n_dim + 1
        L_lb_num, L_lb_den = br["L_lb_num"], br["L_lb_den"]
        gam_lb_iv = iv_from_frac(L_lb_num * L_lb_num, (p * L_lb_den) * (p * L_lb_den))
        w_lb_int = [int(s) for s in br["w_lb_int"]]
        assert len(w_lb_int) == 32 and sum(w_lb_int) == D_scale
        w_lb_iv = [iv_from_frac(v, D_scale) for v in w_lb_int]
        M_dual_iv = [[(0, 0)] * n for _ in range(n)]
        for k in range(32):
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
    # Theorem 1: Order-10 Sector Herm_1(V_0(31))^{T_31} (dim 12)
    # ------------------------------------------------------------------
    verify_t2_dual_lb(Qts_12, 12, pl["t1_dual"], "THM 1a (Fix(T_31) Dual LB)")

    # Theorem 1b: Pure Global Degree-4 Positivstellensatz (Empty Variety!)
    signs_12 = signs_24[:12]

    def mon_sign_12(m):
        sj = 1
        for idx in m:
            sj *= signs_12[idx][1]
        return sj

    mons1 = [()] + [(i,) for i in range(12)]
    mons2 = mons1 + [(i, j) for i in range(12) for j in range(i, 12)]
    mons4 = sorted({mul_mon(a, b) for a in mons2 for b in mons2})
    inv_mons4 = [m for m in mons4 if mon_sign_12(m) == 1]
    inv_idx = {m: i for i, m in enumerate(inv_mons4)}
    n_inv = len(inv_mons4)
    blk2 = {1: [m for m in mons2 if mon_sign_12(m) == 1], -1: [m for m in mons2 if mon_sign_12(m) == -1]}
    assert n_inv == 1444 and len(blk2[1]) == 79 and len(blk2[-1]) == 12

    qbar = {}
    for m in mons2:
        s = (0, 0)
        for k in range(32):
            s = iv_add(s, q_all_12[k][m])
        qbar[m] = iv_div_int(s, 32)

    d_reps = [{m: iv_sub(q_all_12[k][m], qbar[m]) for m in mons2} for k in j_reps]
    res_iv = [(0, 0)] * n_inv
    res_iv[inv_idx[()]] = iv_from_int(-1)

    t1_em = pl["t1_empty"]
    for d_i, m_i, val_str in t1_em["lam_entries"]:
        lam_iv = iv_from_frac(int(val_str), D_scale)
        m = mons2[m_i]
        dd = d_reps[d_i]
        for pm, c_iv in dd.items():
            iid = inv_idx.get(mul_mon(m, pm))
            if iid is not None:
                res_iv[iid] = iv_add(res_iv[iid], iv_mul(lam_iv, c_iv))

    G_int_mats = {}
    single_hit = {}
    for key in (1, -1):
        ms = blk2[key]
        nb = len(ms)
        M_int = unpack_sym_int(t1_em["G_blocks"][str(key)], nb)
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

    assert len(single_hit) == n_inv, f"Not 100% single-hit: {len(single_hit)}/{n_inv}"
    res_bound = [iv_abs_max(iv) for iv in res_iv]
    max_res_int = max(res_bound)

    rho_bounds = {key: [0] * len(blk2[key]) for key in (1, -1)}
    for iid in range(n_inv):
        key, a, b, mult = single_hit[iid]
        ub = -((-res_bound[iid]) // mult)
        rho_bounds[key][a] += ub
        if a != b:
            rho_bounds[key][b] += ub

    print(f"THM 1b (Fix(T_31) Empty Variety): 100% single-hit absorption over {n_inv}/{n_inv} monomials (max |Delta_m| <= {max_res_int} / 10^40, max rho <= {max(max(v) for v in rho_bounds.values())} / 10^40).")
    for key in (1, -1):
        M_int = G_int_mats[key]
        nb = len(M_int)
        M_sh = [[M_int[i][j] * fac_D for j in range(nb)] for i in range(nb)]
        for i in range(nb):
            M_sh[i][i] -= rho_bounds[key][i]
        mp = prove_strict_pd_int(M_sh, SCALE, f"THM 1b G_{key:+d}")
        print(f"  G_{key:+d} ({nb:2d}x{nb:2d}) - diag(rho): STRICT PD (min_piv_lo = {mp} / 10^40, max_rho = {max(rho_bounds[key])} / 10^40)")

    # ------------------------------------------------------------------
    # Theorem 2: Order-5 Sector Herm_1(V_0(31))^{T_31^2} (dim 24)
    # ------------------------------------------------------------------
    verify_t2_dual_lb(Qts_24, 24, pl["t2_dual"], "THM 2a (Fix(T_31^2) Dual LB)")

    # Theorem 2b: Exact 33-Coordinate Neumann Inverse Primal Feasibility UB <= 1.689350 < sqrt(3)
    t2_pr = pl["t2_primal"]
    L_ub_num, L_ub_den = t2_pr["L_ub_num"], t2_pr["L_ub_den"]
    assert L_ub_num * L_ub_num < 3 * L_ub_den * L_ub_den  # Exact L_ub < sqrt(3)
    mu2_ub_iv = iv_from_frac(L_ub_num * L_ub_num, (p * L_ub_den) * (p * L_ub_den))
    M_ub_int = unpack_sym_int(t2_pr["M_ub_flat"], 25)
    coords33 = [tuple(c) for c in t2_pr["coords33"]]
    assert len(coords33) == 33 and coords33[0] == (0, 0)

    res_primal_iv = [iv_sub(iv_from_frac(M_ub_int[0][0], D_scale), iv_from_int(1))]
    for k in range(32):
        s_iv = (0, 0)
        for i in range(25):
            for j in range(25):
                if M_ub_int[i][j] != 0:
                    s_iv = iv_add(s_iv, iv_mul(Qts_24[k][i][j], iv_from_frac(M_ub_int[i][j], D_scale)))
        res_primal_iv.append(iv_sub(s_iv, mu2_ub_iv))
    r_primal_ub = max(iv_abs_max(iv) for iv in res_primal_iv)

    A_iv = [[(0, 0)] * 33 for _ in range(33)]
    A_mid_frac = [[Fraction(0)] * 33 for _ in range(33)]
    for col_c, (ic, jc) in enumerate(coords33):
        if ic == 0 and jc == 0:
            A_iv[0][col_c] = iv_from_int(1)
            A_mid_frac[0][col_c] = Fraction(1)
        mult_c = 1 if ic == jc else 2
        for k in range(32):
            val_iv = iv_mul_int(Qts_24[k][ic][jc], mult_c)
            A_iv[k + 1][col_c] = val_iv
            mid_v, _ = iv_mid_rad(val_iv)
            A_mid_frac[k + 1][col_c] = Fraction(mid_v // (10**28), 10**12)

    B_frac = exact_frac_invert(A_mid_frac)
    B_iv = [[iv_from_frac(B_frac[i][j].numerator, B_frac[i][j].denominator) for j in range(33)] for i in range(33)]
    norm_B_ub = max(sum(iv_abs_max(B_iv[i][j]) for j in range(33)) for i in range(33))

    theta_ub = 0
    for i in range(33):
        row_sum = 0
        for j in range(33):
            s_iv = (0, 0)
            for k in range(33):
                s_iv = iv_add(s_iv, iv_mul(B_iv[i][k], A_iv[k][j]))
            s_iv = iv_sub(iv_from_int(1), s_iv) if i == j else iv_neg(s_iv)
            row_sum += iv_abs_max(s_iv)
        if row_sum > theta_ub:
            theta_ub = row_sum
    assert theta_ub < SCALE // 1000, f"Neumann contraction failed: theta_ub={theta_ub}"

    inv_norm_ub = -((-(norm_B_ub * SCALE)) // (SCALE - theta_ub))
    assert inv_norm_ub < 30 * SCALE, f"Unexpected ||A_true^-1||_inf bound: {inv_norm_ub}"
    delta_max_ub = -((-(inv_norm_ub * r_primal_ub)) // SCALE)

    rho_2b = [0] * 25
    for ic, jc in coords33:
        rho_2b[ic] += delta_max_ub
        if ic != jc:
            rho_2b[jc] += delta_max_ub

    M_ub_sh = [[M_ub_int[i][j] * fac_D for j in range(25)] for i in range(25)]
    for i in range(25):
        M_ub_sh[i][i] -= rho_2b[i]
    min_piv_2b = prove_strict_pd_int(M_ub_sh, SCALE, "THM 2b Primal UB")
    print(
        f"THM 2b PASS: L_2^SDP <= {L_ub_num}/{L_ub_den} < sqrt(3) STRICTLY PD "
        f"(||A_true^-1||_inf <= {inv_norm_ub} / 10^40 < 30, theta_ub <= {theta_ub} / 10^40, "
        f"r_primal <= {r_primal_ub} / 10^40, max_rho = {max(rho_2b)} / 10^40, min_piv_lo = {min_piv_2b} / 10^40)."
    )

    print("\nALL CHECKS PASSED: Unconditional p = 31 Empty-Variety Refutation (Order-10) + Sub-sqrt(3) Bracket (Order-5)!")
    print("Thm 1 (dim 12, Fix(T_31)):   L_2^SDP >= 1.701300, while E_eq(Herm_1(V_0(31))^{T_31}) = empty (L_eq = +inf).")
    print("Thm 2 (dim 24, Fix(T_31^2)): 1.689250 <= L_2^SDP <= 1.689350 < sqrt(3) (canonical benchmark).")


if __name__ == "__main__":
    main()
