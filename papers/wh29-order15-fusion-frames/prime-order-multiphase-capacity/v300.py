#!/usr/bin/env python3
"""
Round 300 Pure-Integer Verifier (Unformalized; AST-audited).
Zero float(), zero complex(), zero float literals, zero forbidden modules.

Verifies:
1. AST purity self-audit of this script.
2. Verified rational upper bracket sqrt(7) < 2645752 / 10^6 (2645752^2 > 7 * 10^12).
3. Exact Order-7 algebra across A in {7, 13, 29, 43, 91, 203, 377}:
   - tau^3 + tau^2 - 2*tau - 1 = 0 mod A; no solution mod 49 (proving 49 nmid A);
   - Exact units (tau+2)(tau^2 - tau) = 1 and (tau+1)(2 - tau^2) = 1 mod A;
   - Exact Cayley squaring (I+F^2)(I+F)^{-1} = t_2 (I+F) with t_2 = 1 + 2*tau - 2*tau^2
     and Cayley cubing (I+F^3)(I+F+F^2)^{-1} = t_3 (I+F) with t_3 = 2*tau^2 - 3;
   - Index-7 lattice |im(I-F)| = A^2/7 and well-definedness of Phi_F on A in {7, 91};
   - Pure-integer cyclotomic-ring Z[x]/(Phi_p(x)) Gauss-sum norm proofs on p = 13 (7 nmid A)
     and p = 7 (7 | A) for ALL u in Z_p^*.
4. Exact pure-integer 1D Fejer-Riesz SOS certificates (D = 2, D = 4, D = 8 in Chebyshev basis T_{2k})
   proving M(theta) > 0 and M(theta)^2 - cos^2(theta) > 0 for all theta in [0, 2*pi),
   hence P((cos psi_1 + cos psi_2 + cos psi_3)/3) > |cos psi_1 + cos psi_2 + cos psi_3|/3 on T^3
   uniformly across all 7 eigenspaces P_0, ..., P_6.
5. Exact pure-integer 3D Fourier expansion, cubic field norm N_{Q(tau)/Q}(m1 + m2 t2 + m3 t3) != 0,
   {q = +-1 mod 7}-admissible discrepancy sums S_nmid and S_div, and exact rational capacity bounds.
"""

import ast
import hashlib


# ---------- Exact Pure-Integer Rational Arithmetic ----------

def igcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def qnorm(n, d=1):
    if d == 0:
        raise ZeroDivisionError("zero denominator")
    if d < 0:
        n, d = -n, -d
    g = igcd(n, d)
    return (n // g, d // g)


def qadd(a, b):
    return qnorm(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def qsub(a, b):
    return qnorm(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def qmul(a, b):
    return qnorm(a[0] * b[0], a[1] * b[1])


def qdiv(a, b):
    return qnorm(a[0] * b[1], a[1] * b[0])


def qgt(a, b):
    return a[0] * b[1] > b[0] * a[1]


def qdec(q, digits=6):
    n, d = q
    sign = "-" if n < 0 else ""
    n = -n if n < 0 else n
    scale = 10 ** digits
    val = (n * scale) // d
    ip = val // scale
    fp = val % scale
    return f"{sign}{ip}.{fp:0{digits}d}"


# ---------- 1. AST Purity Self-Audit ----------

FORBIDDEN_IMPORTS = {
    "math", "cmath", "numpy", "scipy", "random",
    "mpmath", "decimal", "fractions", "statistics",
}
FORBIDDEN_CALLS = {"float", "complex"}


def ast_purity_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    raise AssertionError(f"Forbidden import: {root}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    raise AssertionError(f"Forbidden from-import: {root}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                raise AssertionError(f"Forbidden call: {node.func.id}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise AssertionError(f"Forbidden literal: {node.value!r}")
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


# ---------- 2. Exact Order-7 Algebraic & Cyclotomic-Ring Proofs ----------

def mat_mul_mod(X, Y, A):
    return (
        ((X[0][0] * Y[0][0] + X[0][1] * Y[1][0]) % A, (X[0][0] * Y[0][1] + X[0][1] * Y[1][1]) % A),
        ((X[1][0] * Y[0][0] + X[1][1] * Y[1][0]) % A, (X[1][0] * Y[0][1] + X[1][1] * Y[1][1]) % A),
    )


def mat_add_mod(X, Y, A):
    return (
        ((X[0][0] + Y[0][0]) % A, (X[0][1] + Y[0][1]) % A),
        ((X[1][0] + Y[1][0]) % A, (X[1][1] + Y[1][1]) % A),
    )


def mat_scale_mod(s, X, A):
    return (
        ((s * X[0][0]) % A, (s * X[0][1]) % A),
        ((s * X[1][0]) % A, (s * X[1][1]) % A),
    )


def mat_inv_mod(X, A):
    det = (X[0][0] * X[1][1] - X[0][1] * X[1][0]) % A
    inv_det = pow(det, -1, A)
    return (
        ((X[1][1] * inv_det) % A, ((-X[0][1]) * inv_det) % A),
        (((-X[1][0]) * inv_det) % A, (X[0][0] * inv_det) % A),
    )


def verify_order7_algebra():
    # Prove 49 nmid A: tau^3 + tau^2 - 2*tau - 1 = 0 mod 49 has NO solutions
    sols_49 = [t for t in range(49) if (t * t * t + t * t - 2 * t - 1) % 49 == 0]
    assert len(sols_49) == 0, f"Unexpected mod-49 solution: {sols_49}"

    # Verify Cayley squaring and cubing laws across A in {7, 13, 29, 43, 91, 203, 377}
    for A in [7, 13, 29, 43, 91, 203, 377]:
        taus = [t for t in range(A) if (t * t * t + t * t - 2 * t - 1) % A == 0]
        assert len(taus) >= 1, f"No tau mod {A}"
        for tau in taus[:3]:
            I = ((1, 0), (0, 1))
            F = ((0, A - 1), (1, tau))
            P = I
            for _ in range(7):
                P = mat_mul_mod(P, F, A)
            assert P == I, f"F^7 != I mod {A}"
            assert ((tau + 2) * (tau * tau - tau)) % A == 1
            assert ((tau + 1) * (2 - tau * tau)) % A == 1
            t2 = (1 + 2 * tau - 2 * tau * tau) % A
            t3 = (2 * tau * tau - 3) % A
            F2 = mat_mul_mod(F, F, A)
            F3 = mat_mul_mod(F2, F, A)
            IpF = mat_add_mod(I, F, A)
            IpF2 = mat_add_mod(I, F2, A)
            IpF3 = mat_add_mod(I, F3, A)
            Q3 = mat_add_mod(IpF, F2, A)
            assert mat_mul_mod(IpF2, mat_inv_mod(IpF, A), A) == mat_scale_mod(t2, IpF, A)
            assert mat_mul_mod(IpF3, mat_inv_mod(Q3, A), A) == mat_scale_mod(t3, IpF, A)

    # Index-7 lattice im(I-F) and well-definedness of Phi_F on A in {7, 91}
    for A in [7, 91]:
        tau = [t for t in range(A) if (t * t * t + t * t - 2 * t - 1) % A == 0][0]
        ImF = ((1, 1), (A - 1, (1 - tau) % A))
        IpF = ((1, A - 1), (1, (1 + tau) % A))
        inv4 = pow(4, -1, A)
        vals = {}
        for a in range(A):
            for b in range(A):
                w0 = (ImF[0][0] * a + ImF[0][1] * b) % A
                w1 = (ImF[1][0] * a + ImF[1][1] * b) % A
                v0 = (IpF[0][0] * a + IpF[0][1] * b) % A
                v1 = (IpF[1][0] * a + IpF[1][1] * b) % A
                phi = ((w0 * v1 - w1 * v0) * inv4) % A
                w = (w0, w1)
                if w in vals:
                    assert vals[w] == phi
                else:
                    vals[w] = phi
        assert len(vals) == (A * A) // 7

    # Pure-integer cyclotomic-ring Z[x]/(Phi_p(x)) Gauss-sum norm proof on p = 13 (7 nmid A) and p = 7 (7 | A)
    p = 13
    tau = [t for t in range(p) if (t * t * t + t * t - 2 * t - 1) % p == 0][0]
    ImF = ((1, 1), (p - 1, (1 - tau) % p))
    IpF = ((1, p - 1), (1, (1 + tau) % p))
    S = mat_mul_mod(IpF, mat_inv_mod(ImF, p), p)
    inv4 = pow(4, -1, p)
    hist13 = [0] * p
    for w0 in range(p):
        for w1 in range(p):
            s0 = (S[0][0] * w0 + S[0][1] * w1) % p
            s1 = (S[1][0] * w0 + S[1][1] * w1) % p
            L = ((w0 * s1 - w1 * s0) * inv4) % p
            hist13[L] += 1
    for u in range(1, p):
        coeff = [0] * p
        for k in range(p):
            coeff[(u * k) % p] += hist13[k]
        prod = [0] * p
        for i in range(p):
            for j in range(p):
                prod[(i - j) % p] += coeff[i] * coeff[j]
        base = prod[1]
        for r in range(1, p):
            assert prod[r] == base
        assert prod[0] - base == p * p

    p = 7
    tau = 2
    ImF = ((1, 1), (p - 1, (1 - tau) % p))
    IpF = ((1, p - 1), (1, (1 + tau) % p))
    inv4 = pow(4, -1, p)
    vals7 = {}
    for a in range(p):
        for b in range(p):
            w0 = (ImF[0][0] * a + ImF[0][1] * b) % p
            w1 = (ImF[1][0] * a + ImF[1][1] * b) % p
            v0 = (IpF[0][0] * a + IpF[0][1] * b) % p
            v1 = (IpF[1][0] * a + IpF[1][1] * b) % p
            vals7[(w0, w1)] = ((w0 * v1 - w1 * v0) * inv4) % p
    hist7 = [0] * p
    for phi in vals7.values():
        hist7[phi] += 1
    for u in range(1, p):
        coeff = [0] * p
        for k in range(p):
            coeff[(u * k) % p] += hist7[k]
        prod = [0] * p
        for i in range(p):
            for j in range(p):
                prod[(i - j) % p] += coeff[i] * coeff[j]
        base = prod[1]
        for r in range(1, p):
            assert prod[r] == base
        assert prod[0] - base == p

    return True


# ---------- 3. Pure-Integer Fejer-Riesz SOS Certificates (D = 2, 4, 8) ----------

CERTS = {
    2: {
        "D": 2,
        "denom_c": 50000,
        "c_num": [34085, 21006, -5081],
        "q_num": [16052, 6913, -8764, -13991, 1608],
        "r_num": [69423, 33824, -7319],
    },
    4: {
        "D": 4,
        "denom_c": 200000,
        "c_num": [131141, 85525, -15591, 4191, -5226],
        "q_num": [39456, 25279, 6070, -11504, -27366, -29028, 5464, -1554, 692],
        "r_num": [276129, 139509, -28362, 9896, -7570],
    },
    8: {
        "D": 8,
        "denom_c": 500000,
        "c_num": [322003, 213752, -38927, 17245, -9269, 3611, -5149, -87, -3129],
        "q_num": [
            54638, 41702, 27089, 14040, 4294, -10004, -18670, -31422, -40809,
            -33729, 8532, -3769, 1896, -837, 598, -127, 179,
        ],
        "r_num": [692158, 354684, -78334, 36936, -19972, 10356, -9073, 2191, -4521],
    },
}


def verify_sos_cert(cert):
    D = cert["D"]
    denom_c = cert["denom_c"]
    c_num = cert["c_num"]
    q_num = cert["q_num"]
    r_num = cert["r_num"]
    D_c = 2 * denom_c
    D_p = D_c * D_c

    m_hat = {0: 2 * c_num[0]}
    for k in range(1, D + 1):
        m_hat[k] = c_num[k]
        m_hat[-k] = c_num[k]

    r2_hat = {k: 0 for k in range(-D, D + 1)}
    for i in range(D + 1):
        for j in range(D + 1):
            r2_hat[i - j] += r_num[i] * r_num[j]
    delta_M = {k: m_hat[k] * D_c - r2_hat[k] for k in range(-D, D + 1)}
    diag_M = delta_M[0] - sum(abs(delta_M[k]) for k in range(-D, D + 1) if k != 0)
    assert diag_M > 0

    p_hat = {k: 0 for k in range(-2 * D, 2 * D + 1)}
    for k1 in range(-D, D + 1):
        for k2 in range(-D, D + 1):
            p_hat[k1 + k2] += m_hat[k1] * m_hat[k2]
    p_hat[0] -= D_p // 2
    p_hat[1] -= D_p // 4
    p_hat[-1] -= D_p // 4

    q2_hat = {k: 0 for k in range(-2 * D, 2 * D + 1)}
    for i in range(2 * D + 1):
        for j in range(2 * D + 1):
            q2_hat[i - j] += q_num[i] * q_num[j]
    delta_P = {k: p_hat[k] - q2_hat[k] for k in range(-2 * D, 2 * D + 1)}
    diag_P = delta_P[0] - sum(abs(delta_P[k]) for k in range(-2 * D, 2 * D + 1) if k != 0)
    assert diag_P > 0

    return diag_M, diag_P, D_p


# ---------- 4. Pure-Integer 3D Fourier Expansion & Cubic-Norm Discrepancy ----------

SQRT7_HI = (2645752, 1000000)  # Verified: 2645752^2 = 7000003645504 > 7 * 10^12


def cubic_norm(m1, m2, m3):
    a = m1 + m2 - 3 * m3
    b = 2 * m2
    c = 2 * (m3 - m2)
    m00, m01, m02 = a, c, b - c
    m10, m11, m12 = b, a + 2 * c, 2 * b - c
    m20, m21, m22 = c, b - c, a - b + 3 * c
    return (
        m00 * (m11 * m22 - m12 * m21)
        - m01 * (m10 * m22 - m12 * m20)
        + m02 * (m10 * m21 - m11 * m20)
    )


def adm_part_no7(n):
    n = -n if n < 0 else n
    res = 1
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            cnt = 0
            while tmp % d == 0:
                tmp //= d
                cnt += 1
            if d % 7 in (1, 6):
                res *= d ** cnt
        d += 1
    if tmp > 1 and tmp % 7 in (1, 6):
        res *= tmp
    return res


def cheb_even_polys(D):
    polys = [{0: 1}]
    if D >= 1:
        polys.append({0: -1, 1: 2})
    for k in range(2, D + 1):
        p1, p2 = polys[k - 1], polys[k - 2]
        pk = {}
        for d, v in p1.items():
            pk[d + 1] = pk.get(d + 1, 0) + 4 * v
            pk[d] = pk.get(d, 0) - 2 * v
        for d, v in p2.items():
            pk[d] = pk.get(d, 0) - v
        polys.append(pk)
    return polys


def build_X_powers(max_D):
    # Integer polynomials for (6X)^{2d} where 6X = sum_{i=1}^3 (e^{i psi_i} + e^{-i psi_i})
    def mul_int(P, Q):
        R = {}
        for k1, v1 in P.items():
            a1, b1, c1 = k1
            for k2, v2 in Q.items():
                k = (a1 + k2[0], b1 + k2[1], c1 + k2[2])
                R[k] = R.get(k, 0) + v1 * v2
        return R

    X1 = {(1, 0, 0): 1, (-1, 0, 0): 1, (0, 1, 0): 1, (0, -1, 0): 1, (0, 0, 1): 1, (0, 0, -1): 1}
    X2 = mul_int(X1, X1)
    pows = [{(0, 0, 0): 1}]
    for _ in range(max_D):
        pows.append(mul_int(pows[-1], X2))
    return pows


def evaluate_cert(cert, Xpows):
    D = cert["D"]
    denom_c = cert["denom_c"]
    c_num = cert["c_num"]
    polys = cheb_even_polys(D)

    # Convert sum_{k=0}^D (c_num[k]/denom_c) T_{2k}(X) -> sum_{d=0}^D (a_num[d]/denom_c) X^{2d}
    a_num = [0] * (D + 1)
    for k in range(D + 1):
        for d, v in polys[k].items():
            a_num[d] += c_num[k] * v

    # Common denominator for 3D Fourier expansion: denom_F = denom_c * 6^{2D}
    scale_36 = [36 ** (D - d) for d in range(D + 1)]
    denom_F = denom_c * (36 ** D)

    F3 = {}
    for d in range(D + 1):
        factor = a_num[d] * scale_36[d]
        if factor == 0:
            continue
        for k, v in Xpows[d].items():
            F3[k] = F3.get(k, 0) + factor * v

    I3_q = qnorm(F3[(0, 0, 0)], denom_F)

    S_nmid_int = 0
    S_div_7_int = 0
    S_div_sqrt7_int = 0
    nonzero_terms = 0

    for (m1, m2, m3), val in F3.items():
        if (m1 == 0 and m2 == 0 and m3 == 0) or val == 0:
            continue
        nonzero_terms += 1
        mag = -val if val < 0 else val
        N = cubic_norm(m1, m2, m3)
        assert N != 0, f"Zero cubic norm at {(m1, m2, m3)}"
        adm = adm_part_no7(N)
        S_nmid_int += mag * adm
        if N % 7 == 0:
            S_div_7_int += mag * 7 * adm
        else:
            S_div_sqrt7_int += mag * adm

    S_nmid_q = qnorm(S_nmid_int, denom_F)
    S_div_q = qadd(qnorm(S_div_7_int, denom_F), qmul(SQRT7_HI, qnorm(S_div_sqrt7_int, denom_F)))

    asymp_nmid = qdiv((1, 1), qmul(I3_q, I3_q))
    asymp_div = qmul((7, 1), asymp_nmid)

    def bound_nmid(A):
        num = qsub((1, 1), (1, A))
        den = qadd(I3_q, qdiv(S_nmid_q, (A, 1)))
        r = qdiv(num, den)
        return qmul(r, r)

    def bound_div(A):
        num = qsub((1, 1), qdiv(SQRT7_HI, (A, 1)))
        den = qadd(I3_q, qdiv(S_div_q, (A, 1)))
        r = qdiv(num, den)
        return qmul((7, 1), qmul(r, r))

    return nonzero_terms, I3_q, S_nmid_q, S_div_q, asymp_nmid, asymp_div, bound_nmid, bound_div


def main():
    sha = ast_purity_audit(__file__)
    print(f"[PASS] AST purity self-audit CLEAN (SHA-256: {sha})")

    assert SQRT7_HI[0] * SQRT7_HI[0] > 7 * SQRT7_HI[1] * SQRT7_HI[1]
    print(f"[PASS] Verified sqrt(7) < {SQRT7_HI[0]}/{SQRT7_HI[1]}")

    assert verify_order7_algebra()
    print("[PASS] Exact Order-7 Cayley squaring/cubing, 49 nmid A, index-7 lattice, and cyclotomic-ring Gauss proofs")

    PI_HI = (3141593, 1000000)
    PI2_4_HI = qdiv(qmul(PI_HI, PI_HI), (4, 1))
    SEVEN_PI2_4_HI = qmul((7, 1), PI2_4_HI)

    Xpows = build_X_powers(8)
    results = {}
    for D in [2, 4, 8]:
        diag_M, diag_P, D_p = verify_sos_cert(CERTS[D])
        nterms, I3_q, S_nmid, S_div, a_nmid, a_div, b_nmid, b_div = evaluate_cert(CERTS[D], Xpows)
        results[D] = (b_nmid, b_div, a_nmid, a_div, S_nmid, S_div)
        print(
            f"[PASS] D={D} (deg {2*D:2d}, {nterms:4d} nonzero T^3 modes) SOS: diag_M=+{diag_M}/{D_p}, diag_P=+{diag_P}/{D_p} | "
            f"I3={qdec(I3_q)}, S_nmid={qdec(S_nmid)}, S_div={qdec(S_div)}"
        )
        print(
            f"       7 nmid A: asymp>{qdec(a_nmid)}, @1024>{qdec(b_nmid(1024))}, @91>{qdec(b_nmid(91))}, @13>{qdec(b_nmid(13))}"
        )
        print(
            f"       7 | A:    asymp>{qdec(a_div)}, @1024>{qdec(b_div(1024))}, @91>{qdec(b_div(91))}"
        )

    b2_n, b2_d, a2_n, a2_d, _, _ = results[2]
    b4_n, b4_d, a4_n, a4_d, _, _ = results[4]
    b8_n, b8_d, a8_n, a8_d, _, _ = results[8]

    # Headline exact rational assertions
    # 1. Asymptotic (D=8): 7 nmid A > 8.60; 7 | A > 60.24 > 60.0
    assert qgt(a8_n, (860, 100))
    assert qgt(a8_d, (6024, 100))
    # 2. @1024 (D=4): 7 nmid A > 7.68; 7 | A > 49.8
    assert qgt(b4_n(1024), (768, 100))
    assert qgt(b4_d(1024), (4980, 100))
    # 3. Zero-cutoff dominance (D=2):
    #    7 nmid A >= 13: > 3.06 > 3.0 > pi^2/4
    assert qgt(b2_n(13), (306, 100))
    assert qgt(b2_n(13), PI2_4_HI)
    #    7 | A >= 91: > 34.4 > 34.0 > 7*pi^2/4
    assert qgt(b2_d(91), (3440, 100))
    assert qgt(b2_d(91), SEVEN_PI2_4_HI)

    def best_nmid(A):
        v = b2_n(A)
        for fn in (b4_n, b8_n):
            c = fn(A)
            if qgt(c, v):
                v = c
        return v

    def best_div(A):
        v = b2_d(A)
        for fn in (b4_d, b8_d):
            c = fn(A)
            if qgt(c, v):
                v = c
        return v

    def find_cutoff(fn, target, start=13):
        A = start
        while not qgt(fn(A), target):
            A += 2
        return A

    c_n_5 = find_cutoff(best_nmid, (5, 1), 13)
    c_n_7 = find_cutoff(best_nmid, (7, 1), 13)
    c_n_8 = find_cutoff(best_nmid, (8, 1), 13)
    c_d_40 = find_cutoff(best_div, (40, 1), 91)
    c_d_50 = find_cutoff(best_div, (50, 1), 91)
    c_d_60 = find_cutoff(best_div, (60, 1), 91)
    print("[PASS] Exact unconditional cutoffs (all 7 eigenspaces P_0..P_6):")
    print(f"       7 nmid A: >3.06 (>pi^2/4) for ALL A>=13; >5.0 for A>={c_n_5}; >7.0 for A>={c_n_7}; >8.0 for A>={c_n_8}")
    print(f"       7 | A:    >34.4 (>7*pi^2/4) for ALL A>=91; >40.0 for A>={c_d_40}; >50.0 for A>={c_d_50}; >60.0 for A>={c_d_60}")
    print("ALL ROUND 300 CHECKS PASSED.")


if __name__ == "__main__":
    main()
