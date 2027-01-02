#!/usr/bin/env python3
"""
Standalone Pure-Integer Exact Cyclotomic Verifier for Round 446 (Track 1 / G1-01).

Theorem verified:
  Universal Half-Set Stabilizer Construction of Exact Equiangular Operators on
  V_0(p)^{C_m, +/- M_0} for All Primes p = 1 (mod 6), verified explicitly in
  exact Z[zeta_p] cyclotomic integer arithmetic across p in {7, 13, 19, 31, 37}
  (11,616 exact displacement inner products, exact universal minimal polynomials,
  exact U_DFT conjugacy M_0 <-> -M_0, and canonical Zauner-basis recovery for
  p in {7, 13, 19}).

Standards:
  - Python 3 standard library only (hashlib, sys).
  - Zero floating-point literals, zero TrueDiv ('/') operators, zero external libs.
  - 100% deterministic, bit-identical replay.
"""

import hashlib
import sys


# ============================================================================
# 1. Exact Cyclotomic Arithmetic in Z[zeta_p] (represented as length-(p-1) tuples)
# ============================================================================

def cyc_zero(p):
    return tuple([0] * (p - 1))


def cyc_one(p):
    return (1,) + tuple([0] * (p - 2))


def cyc_int(p, c):
    return (c,) + tuple([0] * (p - 2))


def cyc_zeta(p, e):
    e = e % p
    if e < p - 1:
        lst = [0] * (p - 1)
        lst[e] = 1
        return tuple(lst)
    return tuple([-1] * (p - 1))


def cyc_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cyc_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cyc_neg(a):
    return tuple(-x for x in a)


def cyc_scale(a, k):
    return tuple(x * k for x in a)


def cyc_conj(p, a):
    # conj(zeta^e) = zeta^{-e}
    # a[0] + sum_{e=1}^{p-2} a[e] zeta^e -> a[0] + a[1] zeta^{p-1} + sum_{e=2}^{p-2} a[e] zeta^{p-e}
    # Since zeta^{p-1} = -1 - zeta - ... - zeta^{p-2}:
    c1 = a[1]
    res = [-c1] * (p - 1)
    res[0] += a[0]
    for e in range(2, p - 1):
        res[p - e] += a[e]
    return tuple(res)


def cyc_mul(p, a, b):
    # Polynomial multiplication mod Phi_p(x) = 1 + x + ... + x^{p-1}
    d = p - 1
    tmp = [0] * p
    for i in range(d):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(d):
            bj = b[j]
            if bj == 0:
                continue
            s = i + j
            if s >= p:
                s -= p
            tmp[s] += ai * bj
    c_last = tmp[d]
    return tuple(tmp[i] - c_last for i in range(d))


def cyc_norm_sq(p, a):
    return cyc_mul(p, a, cyc_conj(p, a))


def cyc_is_zero(a):
    for x in a:
        if x != 0:
            return False
    return True


def cyc_is_int(p, a, c):
    if a[0] != c:
        return False
    for i in range(1, p - 1):
        if a[i] != 0:
            return False
    return True


def cyc_div_int(a, k):
    res = []
    for x in a:
        assert x % k == 0, f"Exact division failed: {x} not divisible by {k}"
        res.append(x // k)
    return tuple(res)


# ============================================================================
# 2. Exact Integer Matrix Helpers & WH Displacements
# ============================================================================

def int_mat_mul(A, B):
    n = len(A)
    res = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        ri = res[i]
        for k in range(n):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(n):
                ri[j] += aik * Bk[j]
    return res


def cyc_mat_mul(p, A, B):
    n = len(A)
    z0 = cyc_zero(p)
    res = [[z0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if cyc_is_zero(aik):
                continue
            for j in range(n):
                bkj = B[k][j]
                if cyc_is_zero(bkj):
                    continue
                res[i][j] = cyc_add(res[i][j], cyc_mul(p, aik, bkj))
    return res


def cyc_mat_dag(p, A):
    n = len(A)
    return [[cyc_conj(p, A[j][i]) for j in range(n)] for i in range(n)]


def cyc_mat_conj(p, A):
    n = len(A)
    return [[cyc_conj(p, A[i][j]) for j in range(n)] for i in range(n)]


def make_D_cyc(p, a, b):
    inv2 = (p + 1) // 2
    z0 = cyc_zero(p)
    M = [[z0] * p for _ in range(p)]
    for k in range(p):
        j = (k + a) % p
        e = (inv2 * a * b + b * k) % p
        M[j][k] = cyc_zeta(p, e)
    return M


def make_W_F_cyc(p, F):
    # Unnormalized metaplectic matrix W_F in Z[zeta_p]^{p x p}
    # For b != 0: (W_F)_{j,k} = zeta^{inv2 * invb * (a k^2 - 2 j k + d j^2)}, satisfies W_F W_F^dag = p I_p
    inv2 = (p + 1) // 2
    a, b = F[0][0] % p, F[0][1] % p
    c, d = F[1][0] % p, F[1][1] % p
    assert (a * d - b * c) % p == 1
    assert b != 0
    invb = pow(b, -1, p)
    W = []
    for j in range(p):
        row = []
        for k in range(p):
            e = (inv2 * invb * (a * k * k - 2 * j * k + d * j * j)) % p
            row.append(cyc_zeta(p, e))
        W.append(row)
    return W


def mat2_mul_mod(A, B, p):
    return [
        [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p],
        [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p],
    ]


def mat2_vec_mod(A, v, p):
    return ((A[0][0] * v[0] + A[0][1] * v[1]) % p, (A[1][0] * v[0] + A[1][1] * v[1]) % p)


def legendre(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    if r == 1:
        return 1
    if r == p - 1:
        return -1
    return 0


# ============================================================================
# 3. Prime-Level Verification in Split-Torus Basis
# ============================================================================

def verify_prime_split_torus(p, transcript):
    assert p % 6 == 1
    inv2 = (p + 1) // 2
    k_param = (p - 1) // 6

    # Factor p - 1 = 2^e * m with m odd
    m = p - 1
    e_two = 0
    while m % 2 == 0:
        m //= 2
        e_two += 1
    assert m % 3 == 0 and m % 2 == 1

    # Primitive root g mod p
    g = None
    for cand in range(2, p):
        seen = set()
        val = 1
        for _ in range(p - 1):
            val = (val * cand) % p
            seen.add(val)
        if len(seen) == p - 1:
            g = cand
            break
    assert g is not None

    # Maximal odd-order subgroup C_m = <t_m>, and Zauner cube root lam in C_m
    t_m = pow(g, (p - 1) // m, p)
    lam = pow(g, (p - 1) // 3, p)
    assert pow(t_m, m, p) == 1
    assert pow(lam, 3, p) == 1 and lam != 1

    Cm = []
    cur = 1
    for _ in range(m):
        Cm.append(cur)
        cur = (cur * t_m) % p
    Cm_set = set(Cm)
    assert len(Cm_set) == m
    assert (p - 1) not in Cm_set
    assert lam in Cm_set

    # Verify Legendre(t, p) == +1 for every t in C_m (hence unsigned permutation metaplectic action)
    for t in Cm:
        assert legendre(t, p) == 1

    # Build unsigned permutation matrices U_{C_m} (for diag(t_m, t_m^-1)) and U_Z (for diag(lam, lam^-1))
    z0 = cyc_zero(p)
    z1 = cyc_one(p)
    U_Cm = [[z0] * p for _ in range(p)]
    U_Z = [[z0] * p for _ in range(p)]
    U_P = [[z0] * p for _ in range(p)]
    for k in range(p):
        U_Cm[(t_m * k) % p][k] = z1
        U_Z[(lam * k) % p][k] = z1
        U_P[(-k) % p][k] = z1

    # Verify exact WH generator covariance for U_Cm, U_Z, A_{M0}=C, A_{-M0}=U_P C, and U_DFT
    F_Cm = [[t_m, 0], [0, pow(t_m, -1, p)]]
    F_Z_diag = [[lam, 0], [0, pow(lam, -1, p)]]
    M0_diag = [[1, 0], [0, p - 1]]
    negM0_diag = [[p - 1, 0], [0, 1]]
    F_DFT = [[0, p - 1], [1, 0]]
    W_DFT = make_W_F_cyc(p, F_DFT)

    # Check W_DFT W_DFT^dag == p I_p
    W_DFT_dag = cyc_mat_dag(p, W_DFT)
    prod_dft = cyc_mat_mul(p, W_DFT, W_DFT_dag)
    for i in range(p):
        for j in range(p):
            assert cyc_is_int(p, prod_dft[i][j], p if i == j else 0)

    # Check WH covariance on generators (1,0) and (0,1)
    for v in ((1, 0), (0, 1)):
        Dv = make_D_cyc(p, v[0], v[1])
        # U_Cm D_v U_Cm^dag == D_{F_Cm v}
        lhs = cyc_mat_mul(p, cyc_mat_mul(p, U_Cm, Dv), cyc_mat_dag(p, U_Cm))
        rhs = make_D_cyc(p, *mat2_vec_mod(F_Cm, v, p))
        assert lhs == rhs
        # U_Z D_v U_Z^dag == D_{F_Z_diag v}
        lhs = cyc_mat_mul(p, cyc_mat_mul(p, U_Z, Dv), cyc_mat_dag(p, U_Z))
        rhs = make_D_cyc(p, *mat2_vec_mod(F_Z_diag, v, p))
        assert lhs == rhs
        # A_{M0} D_v A_{M0}^{-1} = conj(D_v) == D_{M0_diag v}
        lhs = cyc_mat_conj(p, Dv)
        rhs = make_D_cyc(p, *mat2_vec_mod(M0_diag, v, p))
        assert lhs == rhs
        # A_{-M0} D_v A_{-M0}^{-1} = U_P conj(D_v) U_P == D_{negM0_diag v}
        lhs = cyc_mat_mul(p, cyc_mat_mul(p, U_P, cyc_mat_conj(p, Dv)), U_P)
        rhs = make_D_cyc(p, *mat2_vec_mod(negM0_diag, v, p))
        assert lhs == rhs
        # W_DFT D_v W_DFT^dag == p D_{F_DFT v}
        lhs = cyc_mat_mul(p, cyc_mat_mul(p, W_DFT, Dv), W_DFT_dag)
        rhs = make_D_cyc(p, *mat2_vec_mod(F_DFT, v, p))
        for i in range(p):
            for j in range(p):
                assert lhs[i][j] == cyc_scale(rhs[i][j], p)

    # Check U_Z^3 == I_p and Tr(U_Z) == 1
    UZ2 = cyc_mat_mul(p, U_Z, U_Z)
    UZ3 = cyc_mat_mul(p, UZ2, U_Z)
    for i in range(p):
        for j in range(p):
            assert cyc_is_int(p, UZ3[i][j], 1 if i == j else 0)
    tr_UZ = cyc_zero(p)
    for i in range(p):
        tr_UZ = cyc_add(tr_UZ, U_Z[i][i])
    assert cyc_is_int(p, tr_UZ, 1)

    # Check F_DFT M0 F_DFT^-1 == -M0 and W_DFT U_Cm W_DFT^dag == p U_Cm^dag
    F_DFT_inv = [[0, 1], [p - 1, 0]]
    assert mat2_mul_mod(mat2_mul_mod(F_DFT, M0_diag, p), F_DFT_inv, p) == negM0_diag
    lhs_cm = cyc_mat_mul(p, cyc_mat_mul(p, W_DFT, U_Cm), W_DFT_dag)
    U_Cm_dag = cyc_mat_dag(p, U_Cm)
    for i in range(p):
        for j in range(p):
            assert lhs_cm[i][j] == cyc_scale(U_Cm_dag[i][j], p)

    # Enumerate coset pairs of C_m in F_p^* and count all 2^{2^{e-1}} C_m-invariant half-sets
    coset_pairs = []
    used = set()
    for x in range(1, p):
        if x in used:
            continue
        c_pos = frozenset((x * t) % p for t in Cm)
        c_neg = frozenset(((-x) * t) % p for t in Cm)
        assert c_pos.isdisjoint(c_neg)
        coset_pairs.append((c_pos, c_neg))
        used |= c_pos | c_neg
    num_pairs = len(coset_pairs)
    assert num_pairs == (1 << (e_two - 1))
    num_half_sets = 1 << num_pairs

    # Canonical C_m-invariant half-set S (first coset of each pair)
    S = set()
    for c_pos, _ in coset_pairs:
        S |= set(c_pos)
    negS = set((-x) % p for x in S)
    assert len(S) == (p - 1) // 2
    assert S.isdisjoint(negS)
    assert len(S | negS) == p - 1
    for x in S:
        assert (t_m * x) % p in S

    # Construct the 4 exact integer-scaled operators in split-torus basis:
    #   Family I+ : B1p = 1 * rho_S^{(1,+)}     (scale = 1,  |Tr|^2 = 1)
    #   Family I- : B1m = 1 * rho_S^{(1,-)}     (scale = 1,  |Tr|^2 = 1)
    #   Family II : B2  = p * rho_S^{(2)}       (scale = p,  |Tr|^2 = 1)
    #   Family III: B3  = 3p * rho_S^{(3)}      (scale = 3p, |Tr|^2 = 1/9)
    B1p = [[0] * p for _ in range(p)]
    B1m = [[0] * p for _ in range(p)]
    B2 = [[2] * p for _ in range(p)]
    B3 = [[2] * p for _ in range(p)]
    B1p[0][0] = 1
    B1m[0][0] = 1
    B2[0][0] = 2 - p
    B3[0][0] = 2 + p
    for x in S:
        B1p[0][x] = 1
        B1p[x][0] = 1
        B1m[0][x] = -1
        B1m[x][0] = -1
        B2[0][x] = 2 - p
        B2[x][0] = 2 - p
        B3[0][x] = 2 - p
        B3[x][0] = 2 - p

    families = [
        ("I+", B1p, 1, 1, 1),
        ("I-", B1m, 1, 1, 1),
        ("II", B2, p, 1, 1),
        ("III", B3, 3 * p, 1, 9),
    ]

    # Exact verification of Hermiticity, Trace, C_m-support, A_{M0}-invariance,
    # ALL p^2 - 1 WH displacement inner products in Z[zeta_p], purity, and universal minimal polynomials!
    checked_displacements = 0
    for fname, B, scale, num_g, den_g in families:
        # 1) Real symmetric (hence Hermitian and A_{M0}-fixed) & exact trace == scale
        tr = 0
        for i in range(p):
            tr += B[i][i]
            for j in range(p):
                assert B[i][j] == B[j][i]
        assert tr == scale

        # 2) Exact support on V_0(p)^{C_m}: U_{C_m} B == B (i.e. B[t_m^-1 i][j] == B[i][j])
        #    Wait: U_{C_m} |k> = |t_m k>, so (U_{C_m} B)[i][j] = B[t_m^-1 i][j]
        #    Verify both U_{C_m} B == B and U_Z B == B!
        inv_tm = pow(t_m, -1, p)
        inv_lam = pow(lam, -1, p)
        for i in range(p):
            ri_tm = (inv_tm * i) % p
            ri_lam = (inv_lam * i) % p
            for j in range(p):
                assert B[ri_tm][j] == B[i][j]
                assert B[ri_lam][j] == B[i][j]

        # 3) Exact equiangularity across ALL p^2 - 1 non-zero displacements (a,b) in Z[zeta_p]
        #    Tr(B D_{a,b}) = sum_k B[k][(k+a)%p] * zeta^{(inv2*a*b + b*k)%p}
        #    Must satisfy |Tr(B D_{a,b})|^2 * den_g == num_g * scale^2 in Z[zeta_p]!
        target_norm_sq = num_g * scale * scale
        for a in range(p):
            for b in range(p):
                if a == 0 and b == 0:
                    continue
                acc = [0] * p
                ab_half = (inv2 * a * b) % p
                for k in range(p):
                    val = B[k][(k + a) % p]
                    if val != 0:
                        acc[(ab_half + b * k) % p] += val
                c_last = acc[p - 1]
                zval = tuple(acc[i] - c_last for i in range(p - 1))
                nsq = cyc_norm_sq(p, zval)
                assert cyc_is_int(p, cyc_scale(nsq, den_g), target_norm_sq)
                checked_displacements += 1

        # 4) Exact purity & universal minimal polynomial in Z^{p x p}!
        B2_mat = int_mat_mul(B, B)
        tr_B2 = sum(B2_mat[i][i] for i in range(p))
        if fname in ("I+", "I-"):
            # Tr(rho^2) = p, rho^3 - rho^2 - ((p-1)/2) rho = 0
            assert tr_B2 == p * scale * scale
            B3_mat = int_mat_mul(B2_mat, B)
            half_pm1 = (p - 1) // 2
            for i in range(p):
                for j in range(p):
                    assert B3_mat[i][j] - B2_mat[i][j] - half_pm1 * B[i][j] == 0
        elif fname == "II":
            # Tr(rho^2) = p -> Tr(B^2) = p^3
            # p rho^4 - p rho^3 - (p(p-1)/2) rho^2 + ((p-1)^2/2) rho = 0
            # Multiply by p^3 (since B = p rho):
            # B^4 - p B^3 - (p^2 (p-1)/2) B^2 + (p^2 (p-1)^2 / 2) B = 0
            assert tr_B2 == p * p * p
            B3_mat = int_mat_mul(B2_mat, B)
            B4_mat = int_mat_mul(B3_mat, B)
            c2 = (p * p * (p - 1)) // 2
            c1 = (p * p * (p - 1) * (p - 1)) // 2
            for i in range(p):
                for j in range(p):
                    assert B4_mat[i][j] - p * B3_mat[i][j] - c2 * B2_mat[i][j] + c1 * B[i][j] == 0
        elif fname == "III":
            # Tr(rho^2) = (p^2 + 8) / (9p) -> Tr(B^2) = 9p^2 * (p^2+8)/(9p) = p*(p^2+8)
            # 3p rho^4 - 3p rho^3 - k(6k-7) rho^2 + 2 k^2 rho = 0  (B = 3p rho)
            # Multiply by (3p)^3 = 27 p^3:
            # B^4 - 3p B^3 - 3p k(6k-7) B^2 + 18 p^2 k^2 B = 0
            assert tr_B2 == p * (p * p + 8)
            B3_mat = int_mat_mul(B2_mat, B)
            B4_mat = int_mat_mul(B3_mat, B)
            c2 = 3 * p * k_param * (6 * k_param - 7)
            c1 = 18 * p * p * k_param * k_param
            for i in range(p):
                for j in range(p):
                    assert B4_mat[i][j] - 3 * p * B3_mat[i][j] - c2 * B2_mat[i][j] + c1 * B[i][j] == 0

    # 5) Verify U_DFT conjugate of Family III lies in E(V_0(p))^{C_m, -M_0} in exact Z[zeta_p]
    #    Let B3_cyc = B3 as Z[zeta_p] matrix; B3_neg = W_DFT B3_cyc W_DFT^dag = p * (3p * rho^{(-)})
    B3_cyc = [[cyc_int(p, B3[i][j]) for j in range(p)] for i in range(p)]
    B3_neg = cyc_mat_mul(p, cyc_mat_mul(p, W_DFT, B3_cyc), W_DFT_dag)
    # Check U_Cm B3_neg == B3_neg and A_{-M0} B3_neg A_{-M0}^{-1} == B3_neg (i.e. U_P conj(B3_neg) U_P == B3_neg)
    lhs_u = cyc_mat_mul(p, U_Cm, B3_neg)
    assert lhs_u == B3_neg
    lhs_a = cyc_mat_mul(p, cyc_mat_mul(p, U_P, cyc_mat_conj(p, B3_neg)), U_P)
    assert lhs_a == B3_neg

    msg = (
        f"[PASS p={p:2d}] e={e_two}, m={m:2d}, #half-sets={num_half_sets}, "
        f"WH_cov=OK, 4 families exact on {checked_displacements} displacements, "
        f"minpolys=OK, U_DFT(M0<->-M0)=OK."
    )
    print(msg)
    transcript.append(msg)
    return checked_displacements


# ============================================================================
# 4. Canonical Zauner-Basis Conjugation Verification for p in {7, 13, 19}
# ============================================================================

def verify_canonical_zauner_bridge(p, M0_canon, transcript):
    """
    Construct exact S in SL_2(F_p) conjugating split-torus (diag(lam, lam^-1), diag(1,-1))
    to canonical Zauner (F_Z = [[0, p-1], [1, p-1]], M0_canon), and verify in exact Z[zeta_p]
    that U_S rho_S^{(3)} U_S^dag lies in E(V_0(p))^{C_m, M0_canon} with exact |Tr|^2 = 1/9
    for all p^2 - 1 displacements and exact universal quartic identity!
    """
    inv2 = (p + 1) // 2
    F_Z = [[0, p - 1], [1, p - 1]]
    # Verify M0_canon is a Zauner-commuting anti-unitary involution (det = -1, M0^2 = I, M0 F_Z = F_Z M0)
    det_m0 = (M0_canon[0][0] * M0_canon[1][1] - M0_canon[0][1] * M0_canon[1][0]) % p
    assert det_m0 == p - 1
    assert mat2_mul_mod(M0_canon, M0_canon, p) == [[1, 0], [0, 1]]
    assert mat2_mul_mod(M0_canon, F_Z, p) == mat2_mul_mod(F_Z, M0_canon, p)

    # Find eigenvectors v_+ (M0 v_+ = +v_+) and v_- (M0 v_- = -v_-) with det([v_+, v_-]) == 1 (mod p)
    vp = None
    vm = None
    for a in range(p):
        for b in range(p):
            if a == 0 and b == 0:
                continue
            mv = mat2_vec_mod(M0_canon, (a, b), p)
            if mv == (a, b) and vp is None:
                vp = (a, b)
            elif mv == ((-a) % p, (-b) % p) and vm is None:
                vm = (a, b)
    assert vp is not None and vm is not None
    det_v = (vp[0] * vm[1] - vp[1] * vm[0]) % p
    assert det_v != 0
    inv_det = pow(det_v, -1, p)
    vm = ((vm[0] * inv_det) % p, (vm[1] * inv_det) % p)

    # S_to_canon = [[vp[0], vm[0]], [vp[1], vm[1]]] in SL_2(F_p) maps (1,0)->vp, (0,1)->vm
    S_mat = [[vp[0], vm[0]], [vp[1], vm[1]]]
    assert (S_mat[0][0] * S_mat[1][1] - S_mat[0][1] * S_mat[1][0]) % p == 1
    S_inv = [[S_mat[1][1], (-S_mat[0][1]) % p], [(-S_mat[1][0]) % p, S_mat[0][0]]]

    # Check S_inv M0_canon S_mat == diag(1, -1) and S_inv F_Z S_mat == diag(lam, lam^-1)
    assert mat2_mul_mod(mat2_mul_mod(S_inv, M0_canon, p), S_mat, p) == [[1, 0], [0, p - 1]]
    FZ_conj = mat2_mul_mod(mat2_mul_mod(S_inv, F_Z, p), S_mat, p)
    lam = FZ_conj[0][0]
    assert FZ_conj == [[lam, 0], [0, pow(lam, -1, p)]]
    assert pow(lam, 3, p) == 1 and lam != 1

    # Unitary metaplectic factor F_M0_unit = M0_canon * diag(1, -1) in SL_2(F_p)
    F_M0_unit = mat2_mul_mod(M0_canon, [[1, 0], [0, p - 1]], p)
    assert (F_M0_unit[0][0] * F_M0_unit[1][1] - F_M0_unit[0][1] * F_M0_unit[1][0]) % p == 1

    # Build W_S, W_{F_Z}, W_{F_M0_unit} in Z[zeta_p]^{p x p}
    W_S = make_W_F_cyc(p, S_mat)
    W_S_dag = cyc_mat_dag(p, W_S)
    W_FZ = make_W_F_cyc(p, F_Z)
    W_M0u = make_W_F_cyc(p, F_M0_unit)

    # Quadratic Gauss sum g_p = sum_{t=1}^{p-1} (t/p) zeta^t in Z[zeta_p]
    g_p = cyc_zero(p)
    for t in range(1, p):
        s_leg = legendre(t, p)
        g_p = cyc_add(g_p, cyc_scale(cyc_zeta(p, t), s_leg))
    g_p_sq = cyc_mul(p, g_p, g_p)
    expected_gp_sq = p if (p % 4 == 1) else -p
    assert cyc_is_int(p, g_p_sq, expected_gp_sq)

    # Exact U_Z = eps_Z * g_p^{-1} W_{F_Z}: check (W_{F_Z})^3 == eps_Z * g_p^3 * I_p (find eps_Z in {+1, -1} or {+i, -i})
    # Better: check directly in Z[zeta_p] using g_p * U_Z = s_Z * W_{F_Z} for p=1 mod 4, or (i*g_p) for p=3 mod 4.
    # For both p = 7, 13, 19: check Tr(W_{F_Z}) == +/- g_p!
    tr_WFZ = cyc_zero(p)
    for i in range(p):
        tr_WFZ = cyc_add(tr_WFZ, W_FZ[i][i])
    if tr_WFZ == g_p:
        s_Z = 1
    elif tr_WFZ == cyc_neg(g_p):
        s_Z = -1
    else:
        raise AssertionError("Unexpected Tr(W_FZ)")

    # Construct canonical C_m-invariant half-set S_half and B3 = 3p * rho_S^{(3)}
    m = p - 1
    while m % 2 == 0:
        m //= 2
    g_root = next(c for c in range(2, p) if len(set(pow(c, k, p) for k in range(1, p))) == p - 1)
    t_m = pow(g_root, (p - 1) // m, p)
    Cm = set(pow(t_m, k, p) for k in range(m))
    S_half = set()
    used = set()
    for x in range(1, p):
        if x in used:
            continue
        cp = set((x * t) % p for t in Cm)
        cn = set(((-x) * t) % p for t in Cm)
        S_half |= cp
        used |= cp | cn

    B3 = [[2] * p for _ in range(p)]
    B3[0][0] = 2 + p
    for x in S_half:
        B3[0][x] = 2 - p
        B3[x][0] = 2 - p
    B3_cyc = [[cyc_int(p, B3[i][j]) for j in range(p)] for i in range(p)]

    # Conjugate into canonical Zauner basis:
    # W_S B3_cyc W_S^dag = p * (3p * rho_canon) -> divide every entry by p exactly in Z[zeta_p]!
    raw_canon = cyc_mat_mul(p, cyc_mat_mul(p, W_S, B3_cyc), W_S_dag)
    B3_canon = [[cyc_div_int(raw_canon[i][j], p) for j in range(p)] for i in range(p)]

    # Verify B3_canon = 3p * rho_canon is Hermitian, Tr == 3p, supported on V_0(p), and A_{M0}-fixed!
    tr_c = cyc_zero(p)
    for i in range(p):
        tr_c = cyc_add(tr_c, B3_canon[i][i])
        for j in range(p):
            assert B3_canon[i][j] == cyc_conj(p, B3_canon[j][i])
    assert cyc_is_int(p, tr_c, 3 * p)

    # Support on V_0(p): s_Z * W_FZ * B3_canon == g_p * B3_canon
    lhs_z = cyc_mat_mul(p, W_FZ, B3_canon)
    for i in range(p):
        for j in range(p):
            assert cyc_scale(lhs_z[i][j], s_Z) == cyc_mul(p, g_p, B3_canon[i][j])

    # A_{M0_canon} invariance: W_M0u conj(B3_canon) W_M0u^dag == p * B3_canon
    lhs_m = cyc_mat_mul(p, cyc_mat_mul(p, W_M0u, cyc_mat_conj(p, B3_canon)), cyc_mat_dag(p, W_M0u))
    for i in range(p):
        for j in range(p):
            assert lhs_m[i][j] == cyc_scale(B3_canon[i][j], p)

    # Exact equiangularity |Tr(B3_canon D_{a,b})|^2 == p^2 for ALL p^2 - 1 non-zero (a,b)
    # (since B3_canon = 3p * rho_canon => |Tr(rho_canon D)|^2 = p^2 / (9p^2) = 1/9!)
    for a in range(p):
        for b in range(p):
            if a == 0 and b == 0:
                continue
            ab_half = (inv2 * a * b) % p
            tr_d = cyc_zero(p)
            for k in range(p):
                z_phase = cyc_zeta(p, (ab_half + b * k) % p)
                tr_d = cyc_add(tr_d, cyc_mul(p, B3_canon[k][(k + a) % p], z_phase))
            nsq = cyc_norm_sq(p, tr_d)
            assert cyc_is_int(p, nsq, p * p)

    msg = (
        f"[PASS CANONICAL p={p:2d}] S={S_mat}, M0={M0_canon}, "
        f"B3_canon in Z[zeta_{p}]^{{{p}x{p}}} exact: Hermitian, V_0({p})-supported, "
        f"A_M0-fixed, |Tr(rho D)|^2 = 1/9 on all {p*p-1} displacements."
    )
    print(msg)
    transcript.append(msg)


def main():
    transcript = []
    hdr = "=== Round 446 Pure-Integer Exact Cyclotomic Verifier (All-Primes Half-Set Theorem) ==="
    print(hdr)
    transcript.append(hdr)

    total_disp = 0
    for p in (7, 13, 19, 31, 37):
        total_disp += verify_prime_split_torus(p, transcript)

    # Canonical Zauner-basis exact bridges for p = 7, 13 (R444 M0), 19 (R445 M0)
    # At p=7: M0 = [[1, 3], [2, 6]]? Let's verify: det=6-6=0 no. For F_Z=[[0,6],[1,6]],
    # M0 = [[a, b], [c, -a]] with M0 F_Z = F_Z M0 => [[b, -a-b], [-a, -c+a]] == [[-c, a], [a-c, b+a]]
    # => c = -b, a - c = -a => c = 2a => b = -2a, det = -a^2 - bc = -a^2 + 4a^2 = 3a^2 = -1 mod 7 => 3a^2 = 6 => a^2 = 2 => a = 3!
    # So at p=7: a=3, b=-6=1, c=6, d=4 => M0 = [[3, 1], [6, 4]]!
    # Check: det = 12 - 6 = 6 = -1 mod 7; M0^2 = [[9+6, 3+4],[18+24, 6+16]] = [[1,0],[0,1]];
    # M0 F_Z = [[1, 3], [4, 4]], F_Z M0 = [[1, 3], [4, 4]]! Exact!
    canonical_cases = [
        (7, [[3, 1], [6, 4]]),
        (13, [[2, 9], [4, 11]]),
        (19, [[5, 9], [10, 14]]),
    ]
    for p, M0_c in canonical_cases:
        verify_canonical_zauner_bridge(p, M0_c, transcript)

    summary = (
        f"[ALL CHECKS PASSED] 5 primes (7,13,19,31,37), {total_disp} split-torus exact cyclotomic "
        f"displacements + 3 canonical Zauner-basis exact cyclotomic bridges (7,13,19)."
    )
    print(summary)
    transcript.append(summary)

    digest = hashlib.sha256("\n".join(transcript).encode("utf-8")).hexdigest()
    print(f"R446_SHA256 = {digest}")


if __name__ == "__main__":
    main()
