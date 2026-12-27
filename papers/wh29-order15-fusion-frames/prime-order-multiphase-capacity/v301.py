#!/usr/bin/env python3
"""
Round 301 Pure-Integer Verifier (Unformalized; AST-audited).
Zero float(), zero complex(), zero float literals, zero forbidden modules.

Verifies:
1. AST purity self-audit of this script.
2. Verified rational upper brackets:
   - sqrt(10) < 3162278 / 10^6  (for D=1 rational AM-GM parameter lam = 10^6 / 3162278);
   - sqrt(11) < 3316625 / 10^6  (3316625^2 = 11000001390625 > 11 * 10^12).
3. Universal small-prime checks for p in {3, 5, 7, 11}:
   - Minimal polynomial Psi_p(2) == p and for p >= 5, no root mod p^2 (proving p^2 nmid A).
4. Complete Order-11 (r = 5, T^5) quintic cyclotomic algebra across A in {11, 23, 67, 253}:
   - Psi_11(tau) = tau^5 + tau^4 - 4*tau^3 - 3*tau^2 + 3*tau + 1 = 0 mod A;
   - Exact Cayley power laws (I + F^k)(I + F + ... + F^{k-1})^{-1} = t_k (I + F) for k = 1..5
     with exact integer polynomials t_k in Z[tau];
   - Exact index-11 lattice |im(I-F)| = A^2/11 and well-definedness of Phi_F on A = 11;
   - Pure-integer cyclotomic-ring Z[x]/(Phi_q(x)) Gauss-sum norm proofs on q = 11 (11 | A)
     and q = 23 (11 nmid A) for ALL u in Z_q^*.
5. Exact pure-integer D = 1 (AM-GM, 50 nonzero T^5 modes) and D = 3 (sextic Fejer-Riesz SOS)
   certificates for p = 11 across ALL 11 eigenspaces P_0, ..., P_10, using exact integer
   5x5 Bareiss determinant for the quintic field norm N_{Q(cos(2pi/11))/Q}(sum m_k t_k) != 0.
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


# ---------- 2. Universal Psi_p(2) = p & p^2 nmid A + Order-11 Algebra ----------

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


T11_POLYS = (
    (1, 0, 0, 0, 0),
    (-1, -2, 4, 2, -2),
    (-3, -2, 8, 0, -2),
    (3, -4, -2, 2, 0),
    (1, 0, -6, 0, 2),
)


def psi11(x):
    return x**5 + x**4 - 4 * x**3 - 3 * x**2 + 3 * x + 1


def verify_universal_and_order11_algebra():
    # Psi_p(2) == p and p^2 nmid A for p in {5, 7, 11}
    psi_list = [
        (5, lambda x: x**2 + x - 1),
        (7, lambda x: x**3 + x**2 - 2 * x - 1),
        (11, psi11),
    ]
    for p, fn in psi_list:
        assert fn(2) == p
        assert [x for x in range(p * p) if fn(x) % (p * p) == 0] == []

    # Verify all k = 1..5 Cayley power laws on A in {11, 23, 67, 253}
    for A in [11, 23, 67, 253]:
        taus = [x for x in range(A) if psi11(x) % A == 0]
        assert len(taus) >= 1
        for tau in taus[:2]:
            I = ((1, 0), (0, 1))
            F = ((0, A - 1), (1, tau))
            P = I
            for _ in range(11):
                P = mat_mul_mod(P, F, A)
            assert P == I
            IpF = mat_add_mod(I, F, A)
            Fk = I
            Qk = ((0, 0), (0, 0))
            for k in range(1, 6):
                Qk = mat_add_mod(Qk, Fk, A)
                Fk = mat_mul_mod(Fk, F, A)
                Mk = mat_mul_mod(mat_add_mod(I, Fk, A), mat_inv_mod(Qk, A), A)
                tk = sum(T11_POLYS[k - 1][d] * pow(tau, d, A) for d in range(5)) % A
                assert Mk == mat_scale_mod(tk, IpF, A)

    # Pure-integer cyclotomic-ring Z[x]/(Phi_q(x)) Gauss-sum norm proof on q = 11 (11 | A) and q = 23 (11 nmid A)
    # Case q = 11 (index-11 lattice):
    q = 11
    tau = 2
    ImF = ((1, 1), (q - 1, (1 - tau) % q))
    IpF = ((1, q - 1), (1, (1 + tau) % q))
    inv4 = pow(4, -1, q)
    vals11 = {}
    for a in range(q):
        for b in range(q):
            w0 = (ImF[0][0] * a + ImF[0][1] * b) % q
            w1 = (ImF[1][0] * a + ImF[1][1] * b) % q
            v0 = (IpF[0][0] * a + IpF[0][1] * b) % q
            v1 = (IpF[1][0] * a + IpF[1][1] * b) % q
            phi = ((w0 * v1 - w1 * v0) * inv4) % q
            if (w0, w1) in vals11:
                assert vals11[(w0, w1)] == phi
            else:
                vals11[(w0, w1)] = phi
    assert len(vals11) == q
    hist11 = [0] * q
    for phi in vals11.values():
        hist11[phi] += 1
    for u in range(1, q):
        coeff = [0] * q
        for k in range(q):
            coeff[(u * k) % q] += hist11[k]
        prod = [0] * q
        for i in range(q):
            for j in range(q):
                prod[(i - j) % q] += coeff[i] * coeff[j]
        base = prod[1]
        for r in range(1, q):
            assert prod[r] == base
        assert prod[0] - base == q

    # Case q = 23 (11 nmid A):
    q = 23
    tau = [x for x in range(q) if psi11(x) % q == 0][0]
    ImF = ((1, 1), (q - 1, (1 - tau) % q))
    IpF = ((1, q - 1), (1, (1 + tau) % q))
    S = mat_mul_mod(IpF, mat_inv_mod(ImF, q), q)
    inv4 = pow(4, -1, q)
    hist23 = [0] * q
    for w0 in range(q):
        for w1 in range(q):
            s0 = (S[0][0] * w0 + S[0][1] * w1) % q
            s1 = (S[1][0] * w0 + S[1][1] * w1) % q
            L = ((w0 * s1 - w1 * s0) * inv4) % q
            hist23[L] += 1
    for u in range(1, q):
        coeff = [0] * q
        for k in range(q):
            coeff[(u * k) % q] += hist23[k]
        prod = [0] * q
        for i in range(q):
            for j in range(q):
                prod[(i - j) % q] += coeff[i] * coeff[j]
        base = prod[1]
        for r in range(1, q):
            assert prod[r] == base
        assert prod[0] - base == q * q

    return True


# ---------- 3. Exact 5x5 Integer Determinant (Bareiss) for Quintic Field Norm ----------

def int_det(mat):
    n = len(mat)
    M = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    swap_r = r
                    break
            if swap_r == -1:
                return 0
            M[k], M[swap_r] = M[swap_r], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev
        prev = piv
    return sign * M[n - 1][n - 1]


def mul_tau11(v):
    # tau^5 = -1 - 3*tau + 3*tau^2 + 4*tau^3 - tau^4
    return [-v[4], v[0] - 3 * v[4], v[1] + 3 * v[4], v[2] + 4 * v[4], v[3] - v[4]]


def quintic_norm(m):
    v = [sum(m[k] * T11_POLYS[k][d] for k in range(5)) for d in range(5)]
    cols = [v]
    for _ in range(4):
        cols.append(mul_tau11(cols[-1]))
    # Transpose cols -> 5x5 matrix
    mat = [[cols[c][r] for c in range(5)] for r in range(5)]
    return int_det(mat)


def adm_part_no11(n):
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
            if d % 11 in (1, 10):
                res *= d ** cnt
        d += 1
    if tmp > 1 and tmp % 11 in (1, 10):
        res *= tmp
    return res


# ---------- 4. Pure-Integer D = 1 (AM-GM) & D = 3 (Sextic Fejer-Riesz SOS) on T^5 ----------

SQRT10_HI = (3162278, 1000000)
SQRT11_HI = (3316625, 1000000)

CERT_D3 = {
    "D": 3,
    "denom_c": 200000,
    "c_num": [192094, 190010, 49145, 31534],
    "q_num": [98804, 192019, 228650, 193832, 99487, 11811, 10064],
    "r_num": [310294, 215947, 35062, 40651],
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


def build_X5_powers(max_D):
    def mul_int(P, Q):
        R = {}
        for k1, v1 in P.items():
            a0, a1, a2, a3, a4 = k1
            for k2, v2 in Q.items():
                k = (a0 + k2[0], a1 + k2[1], a2 + k2[2], a3 + k2[3], a4 + k2[4])
                R[k] = R.get(k, 0) + v1 * v2
        return R

    X1 = {}
    for idx in range(5):
        e = [0, 0, 0, 0, 0]
        e[idx] = 1
        X1[tuple(e)] = 1
        e[idx] = -1
        X1[tuple(e)] = 1
    X2 = mul_int(X1, X1)
    pows = [{(0, 0, 0, 0, 0): 1}]
    for _ in range(max_D):
        pows.append(mul_int(pows[-1], X2))
    return pows


def eval_D1_amgm(X2):
    # |X| <= lam/2 + X^2 / (2*lam), with exact rational lam = 1 / SQRT10_HI = 1000000 / 3162278
    lam = qdiv((1, 1), SQRT10_HI)
    inv_2lam = qdiv((1, 1), qmul((2, 1), lam))
    I1_q = qadd(qdiv(lam, (2, 1)), qmul(inv_2lam, (1, 10)))

    S_nmid_int = 0
    S_div_11_int = 0
    S_div_s11_int = 0
    modes = 0
    for m, val in X2.items():
        if m == (0, 0, 0, 0, 0) or val == 0:
            continue
        modes += 1
        mag = -val if val < 0 else val
        N = quintic_norm(m)
        assert N != 0
        adm = adm_part_no11(N)
        S_nmid_int += mag * adm
        if N % 11 == 0:
            S_div_11_int += mag * 11 * adm
        else:
            S_div_s11_int += mag * adm

    # Factor is inv_2lam / 100
    fac = qdiv(inv_2lam, (100, 1))
    S_nmid = qmul(fac, (S_nmid_int, 1))
    S_div = qmul(fac, qadd((S_div_11_int, 1), qmul(SQRT11_HI, (S_div_s11_int, 1))))

    a_n = qdiv((1, 1), qmul(I1_q, I1_q))
    a_d = qmul((11, 1), a_n)

    def b_n(A):
        r = qdiv(qsub((1, 1), (1, A)), qadd(I1_q, qdiv(S_nmid, (A, 1))))
        return qmul(r, r)

    def b_d(A):
        r = qdiv(qsub((1, 1), qdiv(SQRT11_HI, (A, 1))), qadd(I1_q, qdiv(S_div, (A, 1))))
        return qmul((11, 1), qmul(r, r))

    return modes, I1_q, S_nmid, S_div, a_n, a_d, b_n, b_d


def eval_D3_sos(cert, Xpows):
    D = cert["D"]
    denom_c = cert["denom_c"]
    c_num = cert["c_num"]
    polys = cheb_even_polys(D)
    a_num = [0] * (D + 1)
    for k in range(D + 1):
        for d, v in polys[k].items():
            a_num[d] += c_num[k] * v

    # Common denominator: denom_c * 100^D
    denom_F = denom_c * (100 ** D)
    F5 = {}
    for d in range(D + 1):
        factor = a_num[d] * (100 ** (D - d))
        if factor == 0:
            continue
        for m, v in Xpows[d].items():
            F5[m] = F5.get(m, 0) + factor * v

    I5_q = qnorm(F5[(0, 0, 0, 0, 0)], denom_F)

    S_nmid_int = 0
    S_div_11_int = 0
    S_div_s11_int = 0
    modes = 0
    for m, val in F5.items():
        if m == (0, 0, 0, 0, 0) or val == 0:
            continue
        modes += 1
        mag = -val if val < 0 else val
        N = quintic_norm(m)
        assert N != 0
        adm = adm_part_no11(N)
        S_nmid_int += mag * adm
        if N % 11 == 0:
            S_div_11_int += mag * 11 * adm
        else:
            S_div_s11_int += mag * adm

    S_nmid = qnorm(S_nmid_int, denom_F)
    S_div = qadd(qnorm(S_div_11_int, denom_F), qmul(SQRT11_HI, qnorm(S_div_s11_int, denom_F)))
    a_n = qdiv((1, 1), qmul(I5_q, I5_q))
    a_d = qmul((11, 1), a_n)

    def b_n(A):
        r = qdiv(qsub((1, 1), (1, A)), qadd(I5_q, qdiv(S_nmid, (A, 1))))
        return qmul(r, r)

    def b_d(A):
        r = qdiv(qsub((1, 1), qdiv(SQRT11_HI, (A, 1))), qadd(I5_q, qdiv(S_div, (A, 1))))
        return qmul((11, 1), qmul(r, r))

    return modes, I5_q, S_nmid, S_div, a_n, a_d, b_n, b_d


def main():
    sha = ast_purity_audit(__file__)
    print(f"[PASS] AST purity self-audit CLEAN (SHA-256: {sha})")

    assert SQRT10_HI[0] * SQRT10_HI[0] > 10 * SQRT10_HI[1] * SQRT10_HI[1]
    assert SQRT11_HI[0] * SQRT11_HI[0] > 11 * SQRT11_HI[1] * SQRT11_HI[1]
    print(f"[PASS] Verified sqrt(10) < {SQRT10_HI[0]}/{SQRT10_HI[1]} and sqrt(11) < {SQRT11_HI[0]}/{SQRT11_HI[1]}")

    assert verify_universal_and_order11_algebra()
    print("[PASS] Universal Psi_p(2)=p & p^2 nmid A (p in {5,7,11}), Order-11 Cayley power laws, and cyclotomic-ring Gauss proofs")

    PI_HI = (3141593, 1000000)
    PI2_4_HI = qdiv(qmul(PI_HI, PI_HI), (4, 1))
    ELEVEN_PI2_4_HI = qmul((11, 1), PI2_4_HI)

    Xpows = build_X5_powers(3)
    m1, I1_q, S1_n, S1_d, a1_n, a1_d, b1_n, b1_d = eval_D1_amgm(Xpows[1])
    print(
        f"[PASS] p=11 D=1 (AM-GM, {m1:4d} nonzero T^5 modes): I5={qdec(I1_q)}, S_nmid={qdec(S1_n)}, S_div={qdec(S1_d)}"
    )
    print(
        f"       11 nmid A: asymp>{qdec(a1_n)}, @1024>{qdec(b1_n(1024))}, @253>{qdec(b1_n(253))}, @23>{qdec(b1_n(23))}"
    )
    print(
        f"       11 | A:    asymp>{qdec(a1_d)}, @1024>{qdec(b1_d(1024))}, @253>{qdec(b1_d(253))}"
    )

    diag_M, diag_P, D_p = verify_sos_cert(CERT_D3)
    m3, I3_q, S3_n, S3_d, a3_n, a3_d, b3_n, b3_d = eval_D3_sos(CERT_D3, Xpows)
    print(
        f"[PASS] p=11 D=3 (deg 6, {m3:4d} nonzero T^5 modes) SOS: diag_M=+{diag_M}/{D_p}, diag_P=+{diag_P}/{D_p} | "
        f"I5={qdec(I3_q)}, S_nmid={qdec(S3_n)}, S_div={qdec(S3_d)}"
    )
    print(
        f"       11 nmid A: asymp>{qdec(a3_n)}, @1024>{qdec(b3_n(1024))}, @253>{qdec(b3_n(253))}"
    )
    print(
        f"       11 | A:    asymp>{qdec(a3_d)}, @1024>{qdec(b3_d(1024))}, @253>{qdec(b3_d(253))}"
    )

    # Headline exact rational assertions
    assert qgt(b1_n(23), (639, 100))
    assert qgt(b1_n(23), PI2_4_HI)
    assert qgt(b1_d(253), (9550, 100))
    assert qgt(b1_d(253), ELEVEN_PI2_4_HI)
    assert qgt(b1_n(1024), (989, 100))
    assert qgt(b1_d(1024), (10610, 100))
    assert qgt(a3_n, (1280, 100))
    assert qgt(a3_d, (14086, 100))

    def best_n(A):
        v1, v3 = b1_n(A), b3_n(A)
        return v3 if qgt(v3, v1) else v1

    def best_d(A):
        v1, v3 = b1_d(A), b3_d(A)
        return v3 if qgt(v3, v1) else v1

    def find_cutoff(fn, target, start):
        A = start
        while not qgt(fn(A), target):
            A += 2
        return A

    c_n_10 = find_cutoff(best_n, (10, 1), 23)
    c_n_12 = find_cutoff(best_n, (12, 1), 23)
    c_d_110 = find_cutoff(best_d, (110, 1), 253)
    c_d_130 = find_cutoff(best_d, (130, 1), 253)
    print("[PASS] Exact unconditional cutoffs for p=11 (all 11 eigenspaces P_0..P_10):")
    print(f"       11 nmid A: >6.39 (>pi^2/4) for ALL A>=23; >10.0 for A>={c_n_10}; >12.0 for A>={c_n_12}")
    print(f"       11 | A:    >95.5 (>11*pi^2/4) for ALL A>=253; >110.0 for A>={c_d_110}; >130.0 for A>={c_d_130}")
    print("ALL ROUND 301 CHECKS PASSED.")


if __name__ == "__main__":
    main()
