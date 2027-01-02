#!/usr/bin/env python3
"""
Standalone Pure-Integer Exact & Outward-Rounded Interval Verifier for Round 447 (Track 1 / G1-01).

Theorem verified:
  Unconditional Arbitrary-Rank PSD and Complex Rank-1 WH-SIC Obstruction on the
  Full Complex 3-Dimensional Maximal Odd-Order Split-Torus Subspace
  V_0(p)^{C_{(p-1)/2}} = (C^p)^{C_{(p-1)/2}} for p in {31, 43, 67, 79}.

  No anti-unitary symmetry, parity, or rank-1 restriction is assumed: a single
  9x9 strictly positive definite quadratic certificate S_p(gamma) in Herm(3)
  (certified via pure-integer outward-rounded interval LDL^T at scale S = 10^40)
  rules out:
    (1) ALL unit-trace Hermitian equiangular operators with L(H) <= L_cert > sqrt(3),
    (2) ALL positive semidefinite equiangular quantum states of ANY rank (1, 2, 3),
    (3) ALL complex rank-1 WH-SIC fiducial vectors with explicit uniform gap delta_1 > 0.

Standards:
  - Python 3 standard library only (hashlib, math, sys).
  - Zero floating-point literals, zero TrueDiv ('/') operators, zero external libs.
  - 100% deterministic, bit-identical replay.
"""

import hashlib
import math
import sys

S = 10 ** 40
WEIGHT_DATA = {'31': {'p': 31, 'w_int': [525, 530, -469, 603, 1205, -503, -497, 41, 205, 166, 2697, -76, 1015, -40, 91, -590, -528], 'gamma_cert_pct': 124, 'd0_int': 98}, '43': {'p': 43, 'w_int': [481, 487, 1080, -104, 52, -631, 585, -763, 635, 531, 113, 2311, -722, -474, 426, -475, 199, 1765, -246, 1476, -479, -263, -529], 'gamma_cert_pct': 126, 'd0_int': 98}, '67': {'p': 67, 'w_int': [448, 453, 161, 569, -580, 106, 742, 108, 1110, -309, 669, 1246, -383, -261, -400, 2572, -766, -369, 385, -292, -779, 210, -665, 879, 3, -285, -284, -588, 1357, 1966, 858, 198, 37, -476, 129], 'gamma_cert_pct': 129, 'd0_int': 99}, '79': {'p': 79, 'w_int': [439, 444, -394, 357, 760, 93, -393, 1722, -177, 1038, -245, 87, 148, -250, 1393, -388, -415, 1431, 19, -414, -154, 771, -390, -346, -313, 669, -10, 164, 331, -310, 1417, -22, 226, -419, -375, -433, 246, -43, 1240, 1824, -377], 'gamma_cert_pct': 129, 'd0_int': 98}}


# ============================================================================
# 1. Pure-Integer Outward-Rounded Interval Arithmetic at Scale S = 10^40
# ============================================================================

def fdiv(a, b):
    assert b > 0
    return a // b


def cdiv(a, b):
    assert b > 0
    return -((-a) // b)


def iv_const(n):
    v = n * S
    return (v, v)


def iv_rat(num, den):
    assert den > 0
    return (fdiv(num * S, den), cdiv(num * S, den))


def iv_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def iv_neg(x):
    return (-x[1], -x[0])


def iv_scale_int(x, k):
    if k >= 0:
        return (x[0] * k, x[1] * k)
    return (x[1] * k, x[0] * k)


def iv_mul(x, y):
    p1 = x[0] * y[0]
    p2 = x[0] * y[1]
    p3 = x[1] * y[0]
    p4 = x[1] * y[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (fdiv(lo, S), cdiv(hi, S))


def iv_div(x, y):
    assert y[0] > 0 or y[1] < 0, "Interval division across zero!"
    if y[1] < 0:
        return iv_div(iv_neg(x), iv_neg(y))
    # y[0] > 0
    cands_lo = [fdiv(x[0] * S, y[0]), fdiv(x[0] * S, y[1]), fdiv(x[1] * S, y[0]), fdiv(x[1] * S, y[1])]
    cands_hi = [cdiv(x[0] * S, y[0]), cdiv(x[0] * S, y[1]), cdiv(x[1] * S, y[0]), cdiv(x[1] * S, y[1])]
    return (min(cands_lo), max(cands_hi))


def iv_sqrt_int(n):
    assert n >= 0
    target = n * S * S
    r = math.isqrt(target)
    if r * r == target:
        return (r, r)
    return (r, r + 1)


def iv_atan_inv(m):
    # arctan(1/m) = sum_{k>=0} (-1)^k / ((2k+1) m^{2k+1})
    lo = 0
    hi = 0
    p_pow = m
    m2 = m * m
    k = 0
    while True:
        denom = (2 * k + 1) * p_pow
        t_lo = fdiv(S, denom)
        t_hi = cdiv(S, denom)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_lo == 0:
            if k % 2 == 0:
                lo -= t_hi
            else:
                hi += t_hi
            break
        p_pow *= m2
        k += 1
    return (lo, hi)


def iv_pi():
    # Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)
    a = iv_scale_int(iv_atan_inv(5), 16)
    b = iv_scale_int(iv_atan_inv(239), 4)
    return iv_sub(a, b)


def iv_cos_sin(theta):
    # Taylor series for cos(theta), sin(theta) with |theta| <= 2*pi + 1
    # Use 60 terms (since (7^120)/120! < 10^-97 << 10^-40)
    x2 = iv_mul(theta, theta)
    # cos
    c_acc = iv_const(1)
    term = iv_const(1)
    for k in range(1, 55):
        term = iv_mul(term, x2)
        d = (2 * k - 1) * (2 * k)
        term = (fdiv(term[0], d), cdiv(term[1], d))
        term = iv_neg(term)
        c_acc = iv_add(c_acc, term)
    # Tail bound for cos: |theta|^{110}/110! < 1 (in units of S^-1, since 7^110 / 110! < 10^-85)
    c_acc = (c_acc[0] - 2, c_acc[1] + 2)
    # sin
    s_acc = theta
    term = theta
    for k in range(1, 55):
        term = iv_mul(term, x2)
        d = (2 * k) * (2 * k + 1)
        term = (fdiv(term[0], d), cdiv(term[1], d))
        term = iv_neg(term)
        s_acc = iv_add(s_acc, term)
    s_acc = (s_acc[0] - 2, s_acc[1] + 2)
    return (c_acc, s_acc)


def civ_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]))


def civ_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def civ_mul(a, b):
    re = iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))
    im = iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0]))
    return (re, im)


def civ_conj(a):
    return (a[0], iv_neg(a[1]))


def iv_ldlt_min_pivot(A):
    # Pure-integer interval LDL^T for symmetric n x n matrix A; asserts strict PD!
    n = len(A)
    L = [[iv_const(0)] * n for _ in range(n)]
    D = [iv_const(0)] * n
    for j in range(n):
        acc = A[j][j]
        for k in range(j):
            lk2 = iv_mul(L[j][k], L[j][k])
            acc = iv_sub(acc, iv_mul(lk2, D[k]))
        assert acc[0] > 0, f"LDL^T pivot {j} not strictly positive: lo={acc[0]}"
        D[j] = acc
        L[j][j] = iv_const(1)
        for i in range(j + 1, n):
            acc_ij = A[i][j]
            for k in range(j):
                acc_ij = iv_sub(acc_ij, iv_mul(iv_mul(L[i][k], L[j][k]), D[k]))
            L[i][j] = iv_div(acc_ij, D[j])
    return min(d[0] for d in D)


def fmt_dec(val, digits=6):
    # Format scaled integer val / S with `digits` decimal places (no floats!)
    sign = "-" if val < 0 else ""
    av = abs(val)
    scale_out = 10 ** (40 - digits)
    q = av // scale_out
    ip = q // (10 ** digits)
    fp = q % (10 ** digits)
    return f"{sign}{ip}.{fp:0{digits}d}"


# ============================================================================
# 2. Exact Split-Torus WH Generator Covariance & Dimension Check (Z[zeta_p])
# ============================================================================

def legendre(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return 1 if r == 1 else (-1 if r == p - 1 else 0)


def check_exact_split_torus_covariance(p):
    assert p % 12 == 7
    m = (p - 1) // 2
    assert m % 2 == 1 and m % 3 == 0
    inv2 = (p + 1) // 2

    # Primitive root g mod p -> generator t_m = g^2 of C_m = QR_p
    g = next(c for c in range(2, p) if len(set(pow(c, k, p) for k in range(1, p))) == p - 1)
    t_m = (g * g) % p
    lam = pow(g, (p - 1) // 3, p)
    assert pow(t_m, m, p) == 1
    assert pow(lam, 3, p) == 1 and lam != 1

    QR = set(pow(t_m, k, p) for k in range(m))
    NQR = set(range(1, p)) - QR
    assert len(QR) == m and len(NQR) == m
    assert (p - 1) in NQR
    assert lam in QR
    for t in QR:
        assert legendre(t, p) == 1

    # Exact WH generator covariance for U_t |k> = |tk> (for t in {t_m, lam}):
    # (U_t D_{a,b} U_t^dag) |k> = U_t D_{a,b} |t^-1 k>
    #   = zeta^{inv2*a*b + b*t^-1*k} |t(t^-1 k + a)> = zeta^{inv2*(ta)*(t^-1 b) + (t^-1 b)*k} |k + ta>
    #   = D_{t a, t^-1 b} |k>
    # Verify explicitly on every basis vector k in 0..p-1 for generators (1,0) and (0,1)!
    for t in (t_m, lam):
        t_inv = pow(t, -1, p)
        for (a, b) in ((1, 0), (0, 1)):
            ta = (t * a) % p
            tb = (t_inv * b) % p
            for k in range(p):
                # LHS: U_t D_{a,b} U_t^dag |k>
                k0 = (t_inv * k) % p
                j_lhs = (t * ((k0 + a) % p)) % p
                e_lhs = (inv2 * a * b + b * k0) % p
                # RHS: D_{ta, tb} |k>
                j_rhs = (k + ta) % p
                e_rhs = (inv2 * ta * tb + tb * k) % p
                assert j_lhs == j_rhs and e_lhs == e_rhs

    # Verify U_Z^3 == I_p and Tr(U_Z) == 1 (k=0 unique fixed point)
    fixed_z = [k for k in range(p) if (lam * k) % p == k]
    assert fixed_z == [0]
    for k in range(p):
        assert (pow(lam, 3, p) * k) % p == k

    # Verify C_m has exactly 3 orbits on F_p: {0}, QR, NQR -> dim_C V_0(p)^{C_m} = 3
    orbits = set()
    for k in range(p):
        orb = frozenset((k * t) % p for t in QR)
        orbits.add(orb)
    assert orbits == {frozenset([0]), frozenset(QR), frozenset(NQR)}
    return QR, NQR


# ============================================================================
# 3. Pure-Integer Interval 9x9 Quadratic Certificate Verification
# ============================================================================

def verify_prime_obstruction(p, rec, pi_iv, transcript):
    QR, NQR = check_exact_split_torus_covariance(p)
    m = (p - 1) // 2
    inv2 = (p + 1) // 2

    # Precompute exact outward-rounded intervals for zeta_p^e = cos(2*pi*e/p) + i sin(2*pi*e/p)
    two_pi_over_p = (fdiv(2 * pi_iv[0], p), cdiv(2 * pi_iv[1], p))
    zetas = []
    for e in range(p):
        if e == 0:
            zetas.append((iv_const(1), iv_const(0)))
        else:
            th = iv_scale_int(two_pi_over_p, e)
            zetas.append(iv_cos_sin(th))

    # Exact constants: inv_r = 1/sqrt(m), inv_r2 = 1/m, inv_sqrt2 = 1/sqrt(2), inv_sqrt2_r = 1/sqrt(2m)
    inv_r = iv_div(iv_const(1), iv_sqrt_int(m))
    inv_r2 = iv_rat(1, m)
    inv_s2 = iv_div(iv_const(1), iv_sqrt_int(2))
    z0 = (iv_const(0), iv_const(0))

    # Helper: compute 9x9 real symmetric interval matrix Q(a, b) = Re(v^* v^T) for displacement (a, b)
    # Basis of Herm(3):
    #   0: |0><0|, 1: |1><1|, 2: |2><2|,
    #   3: (|0><1|+|1><0|)/sqrt(2), 4: i(|0><1|-|1><0|)/sqrt(2),
    #   5: (|0><2|+|2><0|)/sqrt(2), 6: i(|0><2|-|2><0|)/sqrt(2),
    #   7: (|1><2|+|2><1|)/sqrt(2), 8: i(|1><2|-|2><1|)/sqrt(2).
    # For M = B^dag D_{a,b} B:
    #   v[0] = M[0,0], v[1] = M[1,1], v[2] = M[2,2],
    #   v[3] = (M[1,0] + M[0,1]) / sqrt(2), v[4] = i (M[1,0] - M[0,1]) / sqrt(2),
    #   v[5] = (M[2,0] + M[0,2]) / sqrt(2), v[6] = i (M[2,0] - M[0,2]) / sqrt(2),
    #   v[7] = (M[2,1] + M[1,2]) / sqrt(2), v[8] = i (M[2,1] - M[1,2]) / sqrt(2).
    def build_Q_iv(a, b):
        # Compute M[i][j] = <e_i | D_{a,b} | e_j>
        # Since D_{a,b} |k> = zeta^{inv2*a*b + b*k} |k+a>,
        # <e_i | D_{a,b} | e_j> = sum_k conj(B[k+a, i]) * B[k, j] * zeta^{inv2*a*b + b*k}
        M = [[z0] * 3 for _ in range(3)]
        ab_half = (inv2 * a * b) % p
        # Accumulate integer counts of each zeta^e for each (i, j) pair!
        # That way we sum exact integers FIRST and only multiply by zetas[e] ONCE -> ultra-tight intervals!
        counts = [[[0] * p for _ in range(3)] for _ in range(3)]
        for k in range(p):
            j_idx = 0 if k == 0 else (1 if k in QR else 2)
            ka = (k + a) % p
            i_idx = 0 if ka == 0 else (1 if ka in QR else 2)
            e = (ab_half + b * k) % p
            counts[i_idx][j_idx][e] += 1
        scales = [
            [iv_const(1), inv_r, inv_r],
            [inv_r, inv_r2, inv_r2],
            [inv_r, inv_r2, inv_r2],
        ]
        for i in range(3):
            for j in range(3):
                acc_re = iv_const(0)
                acc_im = iv_const(0)
                cnt = counts[i][j]
                for e in range(p):
                    c = cnt[e]
                    if c != 0:
                        acc_re = iv_add(acc_re, iv_scale_int(zetas[e][0], c))
                        acc_im = iv_add(acc_im, iv_scale_int(zetas[e][1], c))
                sc = scales[i][j]
                M[i][j] = (iv_mul(acc_re, sc), iv_mul(acc_im, sc))

        def mul_i(z):
            return (iv_neg(z[1]), z[0])

        v = [
            M[0][0],
            M[1][1],
            M[2][2],
            (iv_mul(civ_add(M[1][0], M[0][1])[0], inv_s2), iv_mul(civ_add(M[1][0], M[0][1])[1], inv_s2)),
            (iv_mul(mul_i(civ_sub(M[1][0], M[0][1]))[0], inv_s2), iv_mul(mul_i(civ_sub(M[1][0], M[0][1]))[1], inv_s2)),
            (iv_mul(civ_add(M[2][0], M[0][2])[0], inv_s2), iv_mul(civ_add(M[2][0], M[0][2])[1], inv_s2)),
            (iv_mul(mul_i(civ_sub(M[2][0], M[0][2]))[0], inv_s2), iv_mul(mul_i(civ_sub(M[2][0], M[0][2]))[1], inv_s2)),
            (iv_mul(civ_add(M[2][1], M[1][2])[0], inv_s2), iv_mul(civ_add(M[2][1], M[1][2])[1], inv_s2)),
            (iv_mul(mul_i(civ_sub(M[2][1], M[1][2]))[0], inv_s2), iv_mul(mul_i(civ_sub(M[2][1], M[1][2]))[1], inv_s2)),
        ]
        Q = [[iv_const(0)] * 9 for _ in range(9)]
        for i in range(9):
            for j in range(9):
                # Re(conj(v[i]) * v[j]) = Re(v[i])*Re(v[j]) + Im(v[i])*Im(v[j])
                Q[i][j] = iv_add(iv_mul(v[i][0], v[j][0]), iv_mul(v[i][1], v[j][1]))
        return Q

    w_int = rec["w_int"]
    gamma_pct = rec["gamma_cert_pct"]
    d0_int = rec["d0_int"]
    assert len(w_int) == m + 2
    sum_w = sum(w_int)
    l1_w = sum(abs(x) for x in w_int)
    assert sum_w > 0 and d0_int > 0 and gamma_pct > 100

    # Accumulate S_Q = sum_k w_k Q_k
    # k=0: (0,1); k=1: (1,0); k=2..m+1: 0.5*(Q(1,b) + Q(1,p-b)) for b=1..m
    S_Q = [[iv_const(0)] * 9 for _ in range(9)]
    Q0 = build_Q_iv(0, 1)
    Q1 = build_Q_iv(1, 0)
    for i in range(9):
        for j in range(9):
            S_Q[i][j] = iv_add(iv_scale_int(Q0[i][j], w_int[0]), iv_scale_int(Q1[i][j], w_int[1]))
    inv2_iv = iv_rat(1, 2)
    for b in range(1, m + 1):
        wb = w_int[b + 1]
        if wb == 0:
            continue
        Qa = build_Q_iv(1, b)
        Qb = build_Q_iv(1, p - b)
        for i in range(9):
            for j in range(9):
                avg = iv_mul(iv_add(Qa[i][j], Qb[i][j]), inv2_iv)
                S_Q[i][j] = iv_add(S_Q[i][j], iv_scale_int(avg, wb))

    # Build Certificate A: A_p = S_Q - (sum_w / (p+1)) T - d0_int * I_9 > 0
    coeff_sic = iv_rat(sum_w, p + 1)
    A_mat = [[S_Q[i][j] for j in range(9)] for i in range(9)]
    for i in range(3):
        for j in range(3):
            A_mat[i][j] = iv_sub(A_mat[i][j], coeff_sic)
    for i in range(9):
        A_mat[i][i] = iv_sub(A_mat[i][i], iv_const(d0_int))
    piv_A = iv_ldlt_min_pivot(A_mat)
    assert piv_A > 0

    # Build Certificate B: B_p = S_Q - (sum_w * gamma_pct / (100*(p+1))) T > 0
    coeff_cert = iv_rat(sum_w * gamma_pct, 100 * (p + 1))
    B_mat = [[S_Q[i][j] for j in range(9)] for i in range(9)]
    for i in range(3):
        for j in range(3):
            B_mat[i][j] = iv_sub(B_mat[i][j], coeff_cert)
    piv_B = iv_ldlt_min_pivot(B_mat)
    assert piv_B > 0

    # Certified lower bounds (pure integer):
    # delta_1 >= d0_int / l1_w, delta_Herm >= d0_int / (3 * l1_w)
    delta1_lb = fdiv(d0_int * S, l1_w)
    deltaH_lb = fdiv(d0_int * S, 3 * l1_w)
    # L_cert = sqrt(3 * gamma_pct / 100)
    L_cert_lb = iv_div(iv_sqrt_int(3 * gamma_pct), iv_const(10))[0]
    assert L_cert_lb > iv_sqrt_int(3)[1]

    msg = (
        f"[PASS p={p:2d}] m={m:2d}, WH_cov=OK, dim=3, sum_w={sum_w}, ||w||_1={l1_w}, "
        f"LDL^T(A_p) d_min>={fmt_dec(piv_A, 4)}, LDL^T(B_p) d_min>={fmt_dec(piv_B, 4)}, "
        f"delta_1>={fmt_dec(delta1_lb, 6)}, delta_Herm>={fmt_dec(deltaH_lb, 6)}, "
        f"PSD_ruled_out L<={fmt_dec(L_cert_lb, 4)} (>sqrt(3))."
    )
    print(msg)
    transcript.append(msg)


def main():
    transcript = []
    hdr = "=== Round 447 Pure-Integer Interval Verifier (Complex 3D Split-Torus Obstructions) ==="
    print(hdr)
    transcript.append(hdr)

    pi_iv = iv_pi()
    for p in (31, 43, 67, 79):
        verify_prime_obstruction(p, WEIGHT_DATA[str(p)], pi_iv, transcript)

    summary = (
        "[ALL CHECKS PASSED] Unconditional arbitrary-rank PSD & complex rank-1 WH-SIC "
        "obstructions certified on V_0(p)^{C_{(p-1)/2}} for p in {31, 43, 67, 79}."
    )
    print(summary)
    transcript.append(summary)

    digest = hashlib.sha256("\n".join(transcript).encode("utf-8")).hexdigest()
    print(f"R447_SHA256 = {digest}")


if __name__ == "__main__":
    main()
