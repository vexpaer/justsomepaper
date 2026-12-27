#!/usr/bin/env python3
"""
Round 298 Pure-Integer Verifier (Unformalized; AST-audited).
Zero float(), zero complex(), zero float literals, zero forbidden modules.

Verifies:
1. AST purity self-audit of this script.
2. Exact algebraic verification of the infinite zero-coprimality {2,3}-smooth tower
   on 3 nmid A (A in {5, 7, 11, 13, 17, 19, 25, 35}):
   - F^2 + F + I = 0 mod A, S_F = (I+F)(I-F)^(-1), L(w) = <w, S_F w>/4;
   - Exact Mobius identities T(t) = (t-3)/(t+1) mod A on the L=3 zero-coprimality
     pairs {(0,-3), (-3,3), (-2,5), (5,1/3), (-4,7/3)};
   - Pure-integer cyclotomic-ring verification (Z[x]/(Phi_A(x))) on A in {5, 7}
     that sum_{w in Z_A^2} x^{u * L(w)} == sigma_A * A (with sigma_A = (A/3) in {+1,-1})
     for EVERY unit u in Z_A^* (proving 100% unit-invariance gamma(t) = sigma_A).
3. Exact pure-integer Fejer-Riesz SOS certificates (degree N = 36, scale L = 3) proving:
   - M_0(psi) >= |f_0(psi)| for ALL psi in [0, 2*pi) (eigenspace P_0, purely rational);
   - M_12(psi) >= |f_12(psi)| for ALL psi in [0, 2*pi) at BOTH rational brackets
     1732050/1000000 < sqrt(3) < 1732051/1000000 (hence for exact sqrt(3),
     covering both eigenspaces P_1 and P_2 by complex conjugation).
4. Pure-integer verification of Fourier amplitude upper bounds r_m^2 >= a_m^2 + b_m^2,
   {2,3}-free discrepancy sums S_{2,3}', exact upper bounds on |f_k(0)|,
   and exact rational capacity inequalities (ZERO odd-coprimality restriction on 3 nmid A):
   - P_1, P_2: asymp > 3.2429 > 3.24 > 3.0; @1024 > 3.2196 > 3.21 > 3.0;
     > 3.0 for ALL odd A >= 95 (3 nmid A); > pi^2/4 for A >= 29; > 2.4 for A >= 23.
   - P_0: asymp > 2.7898 > 2.78 > pi^2/4; @1024 > 2.7615 > 2.76 > pi^2/4 > 2.4;
     > pi^2/4 for ALL odd A >= 85 (3 nmid A); > 2.4 for ALL odd A >= 71 (3 nmid A).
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
    if n == 0:
        return (0, 1)
    g = igcd(n, d)
    return (n // g, d // g)


def qadd(x, y):
    return qnorm(x[0] * y[1] + y[0] * x[1], x[1] * y[1])


def qsub(x, y):
    return qnorm(x[0] * y[1] - y[0] * x[1], x[1] * y[1])


def qmul(x, y):
    return qnorm(x[0] * y[0], x[1] * y[1])


def qdiv(x, y):
    return qnorm(x[0] * y[1], x[1] * y[0])


def qabs(x):
    return (-x[0], x[1]) if x[0] < 0 else x


def qgt(x, y):
    return x[0] * y[1] > y[0] * x[1]


def qge(x, y):
    return x[0] * y[1] >= y[0] * x[1]


def qfmt_dec(x, places=6):
    n, d = x
    sign = "-" if n < 0 else ""
    n = -n if n < 0 else n
    scale = 10 ** places
    scaled = (n * scale) // d
    return f"{sign}{scaled // scale}.{scaled % scale:0{places}d}"


# ---------- 1. AST Purity Self-Audit ----------

FORBIDDEN_MODULES = {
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
                assert root not in FORBIDDEN_MODULES, f"Forbidden import: {root}"
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                assert root not in FORBIDDEN_MODULES, f"Forbidden import: {root}"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), f"Float/complex literal: {node.value}"
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in FORBIDDEN_CALLS, f"Forbidden call: {node.func.id}"
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


# ---------- 2. Exact Algebraic & Cyclotomic-Ring Verification ----------

def poly_mod(p, mod_poly):
    d = len(mod_poly) - 1
    assert mod_poly[d] == 1
    res = list(p)
    while len(res) > d:
        c = res.pop()
        if c != 0:
            shift = len(res) - d
            for i in range(d):
                res[shift + i] -= c * mod_poly[i]
    while len(res) < d:
        res.append(0)
    return res


def verify_23_smooth_algebra():
    cyclo = {
        5: [1, 1, 1, 1, 1],
        7: [1, 1, 1, 1, 1, 1, 1],
    }
    checked_A = 0
    checked_cyclo = 0
    for A in [5, 7, 11, 13, 17, 19, 25, 35]:
        inv3 = pow(3, -1, A)
        inv4 = pow(4, -1, A)
        SF = (((1 * inv3) % A, ((-2) * inv3) % A), ((2 * inv3) % A, ((-1) * inv3) % A))

        # Verify L = 3 zero-coprimality pairs: (0,-3), (-3,3), (-2,5), (5,1/3), (-4,7/3)
        pairs_rat = [
            ((0, 1), (-3, 1)),
            ((-3, 1), (3, 1)),
            ((-2, 1), (5, 1)),
            ((5, 1), (1, 3)),
            ((-4, 1), (7, 3)),
        ]
        for (tn, td), (un, ud) in pairs_rat:
            t_mod = (tn * pow(td, -1, A)) % A
            u_mod = (un * pow(ud, -1, A)) % A
            assert igcd((t_mod + 1) % A, A) == 1
            Tt = ((t_mod - 3) * pow((t_mod + 1) % A, -1, A)) % A
            assert Tt == u_mod, f"Mobius mismatch at A={A}, t={tn}/{td}"

        if A in cyclo:
            mod_p = cyclo[A]
            d = len(mod_p) - 1
            Ls = []
            for p in range(A):
                for q in range(A):
                    r0 = (SF[0][0] * p + SF[0][1] * q) % A
                    r1 = (SF[1][0] * p + SF[1][1] * q) % A
                    Ls.append(((p * r1 - q * r0) * inv4) % A)
            sigma_A = 1 if (A % 3 == 1) else -1
            expected = [sigma_A * A] + [0] * (d - 1)
            for u in range(1, A):
                if igcd(u, A) != 1:
                    continue
                acc = [0] * A
                for lv in Ls:
                    acc[(u * lv) % A] += 1
                red = poly_mod(acc, mod_p)
                assert red == expected, f"Unit-invariance failed at A={A}, u={u}: {red}"
            checked_cyclo += 1
        checked_A += 1
    return checked_A, checked_cyclo


# ---------- 3. Embedded Exact Rational Certificates (L = 3, N = 36) ----------

CERT_P0 = {
    "N": 36,
    "D": 10000,
    "Dq": 1000000,
    "Dr": 100000,
    "a0": 5987,
    "am": [-55, 509, -4737, 254, 59, 6023, 44, -171, -161, -251, -51, 1872, -35, 94, 49, 92, 44, 590, 31, -59, 38, -43, -42, -107, -25, 33, -26, 15, 36, 28, 13, -12, 8, -1, -21, -7],
    "bm": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    "cs": [3045, 0, 0, 2021, 0, 698, 0, -235, 0, 0],
    "rm": [550, 5090, 47370, 2540, 590, 60230, 440, 1710, 1610, 2510, 510, 18720, 350, 940, 490, 920, 440, 5900, 310, 590, 380, 430, 420, 1070, 250, 330, 260, 150, 360, 280, 130, 120, 80, 10, 210, 70],
    "q_minus_re": [-270796, 45194, -4786, 575562, -76113, -29262, -600591, 42538, 56208, 331036, 11358, -33730, -68499, -23305, -6088, 16349, -6476, 12484, -65498, 16861, 13475, 41097, 6003, -13756, 13367, -7818, -12011, -10778, -6075, 5869, -6082, -122, 10761, 1339, 845, 4093, 1292],
    "q_minus_im": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    "q_plus_re": [-132302, -59318, -21382, -232282, -108735, -9256, -255266, -91647, 35994, -205529, -29835, 73532, -163479, 7870, 69671, -156014, -3955, 42913, -135350, -22978, 24395, -67975, -12835, 16022, 1875, 8191, 1502, 21665, 9536, -12370, 919, -1504, -5685, -7380, -3076, 6750, 2645],
    "q_plus_im": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    "meta": [(0, -9, 're'), (0, -9, 'im'), (-9, 9, 'im'), (-6, 15, 're'), (-6, 15, 'im'), (15, 1, 're'), (15, 1, 'im'), (-12, 7, 're'), (-12, 7, 'im'), (3, 0, 'w1_im')],
}

CERT_P12 = {
    "N": 36,
    "D": 10000,
    "Dq": 1000000,
    "Dr": 100000,
    "a0": 5553,
    "am": [-21, 302, 506, -415, 8, -6169, 14, 14, -536, -27, 24, 628, 26, -30, 67, -42, -12, 143, -7, 8, -34, 12, -13, 63, -10, 9, -13, 14, 12, 14, 4, -3, 6, 1, 6, -3],
    "bm": [-4, 37, -173, -391, -23, -5016, -26, 82, -434, 211, 11, 2889, 11, 3, 194, -6, 19, -352, 18, -14, 36, -19, -14, -17, -6, 8, -12, 7, -10, 19, -4, 4, -3, 7, 5, 5],
    "cs": [4552, 2808, 0, 0, -733, -192, -202, 500, 416, -188, -1769],
    "rm": [214, 3043, 5348, 5702, 244, 79510, 296, 832, 6897, 2128, 265, 29565, 283, 302, 2053, 425, 225, 3800, 194, 162, 496, 225, 192, 653, 117, 121, 177, 157, 157, 237, 57, 50, 68, 71, 79, 59],
    "q_minus_re": [-75637, -22877, 733, -285873, -26409, 14565, -108346, 48356, 5742, 291105, 69025, -48142, 279487, 21215, -28854, -27718, 3500, 16997, -110463, 5902, 10757, -5632, 4265, -5368, 1380, -4707, 2943, -14247, 1047, -3406, 2190, -4668, -3270, -3695, 1379, 168, 1983],
    "q_minus_im": [126061, 7016, 14122, -31082, -43489, 20072, -353790, -51874, 60422, -234985, 17564, 38692, 153062, 34775, -22903, 217005, 11220, -19478, 17218, -1798, 4679, -36852, 2049, -4627, 11494, -4531, -6845, -4485, -1444, 2594, 862, 2037, -2707, 4531, 1085, 2841, 0],
    "q_plus_re": [-78299, 22173, 13052, 287071, -22317, -27002, -70519, -55045, 1085, -335580, 85403, 50332, 208175, -17383, -13069, 100494, -750, -9622, -95881, 1279, -6743, 19966, -6155, 4859, -15322, 6396, 1289, 13868, 656, -906, 1527, 1934, 6010, 323, 2025, 528, 1916],
    "q_plus_im": [130499, 937, 17824, 24236, -38786, -32599, -349446, 55755, 65404, 164172, 27660, -12747, 219656, -42645, -38715, -150273, 7312, 14644, -29764, 1460, 2412, 31870, 1743, -177, 4385, -181, 9066, -2130, 5315, -2306, 7448, -1562, 780, -2441, 1301, 2290, 0],
    "meta": [(0, -9, 're'), (0, -9, 'im'), (-9, 9, 're'), (-9, 9, 'im'), (-6, 15, 're'), (-6, 15, 'im'), (15, 1, 're'), (15, 1, 'im'), (-12, 7, 're'), (-12, 7, 'im'), (3, 0, 'w1_im')],
}


def m_23free(m):
    while m % 2 == 0:
        m //= 2
    while m % 3 == 0:
        m //= 3
    return m


def verify_fejer_riesz_sos(ta0, tam, tbm, qr_i, qi_i, Dq):
    N = len(tam)
    assert len(qr_i) == N + 1 and len(qi_i) == N + 1
    Dq2 = Dq * Dq

    q0_num = sum(qr_i[j] * qr_i[j] + qi_i[j] * qi_i[j] for j in range(N + 1))
    res0 = qsub(ta0, qnorm(q0_num, Dq2))

    res_l1 = (0, 1)
    for m in range(1, N + 1):
        re_num = sum(qr_i[j + m] * qr_i[j] + qi_i[j + m] * qi_i[j] for j in range(N + 1 - m))
        im_num = sum(qi_i[j + m] * qr_i[j] - qr_i[j + m] * qi_i[j] for j in range(N + 1 - m))
        da = qsub(tam[m - 1], qnorm(2 * re_num, Dq2))
        db = qsub(tbm[m - 1], qnorm(-2 * im_num, Dq2))
        res_l1 = qadd(res_l1, qadd(qabs(da), qabs(db)))

    margin = qsub(res0, res_l1)
    assert qgt(margin, (0, 1)), f"Fejer-Riesz SOS margin <= 0: {qfmt_dec(margin, 8)}"
    return margin


def build_f_coeffs_exact(k_type, N, cs, meta, s_val):
    L = 3
    f0 = (0, 1)
    fa = [(0, 1)] * N
    fb = [(0, 1)] * N
    if k_type == 0:
        fa[L - 1] = qadd(fa[L - 1], (1, 1))
        zr = (1, 1)
        zi = (0, 1)
    else:
        fa[L - 1] = qadd(fa[L - 1], (-1, 2))
        fb[L - 1] = qadd(fb[L - 1], qdiv(s_val, (2, 1)))
        zr = (-1, 2)
        zi = qdiv(s_val, (2, 1))

    def add_trig(p, cr, ci):
        nonlocal f0
        if p == 0:
            f0 = qadd(f0, cr)
        elif p > 0:
            fa[p - 1] = qadd(fa[p - 1], cr)
            fb[p - 1] = qadd(fb[p - 1], ci)
        else:
            fa[-p - 1] = qadd(fa[-p - 1], cr)
            fb[-p - 1] = qsub(fb[-p - 1], ci)

    for c_val, (p0, p1, part_name) in zip(cs, meta):
        if part_name == "w1_im":
            add_trig(p0, qmul((-1, 1), qmul(c_val, zi)), qmul(c_val, zr))
        elif part_name == "re":
            add_trig(p1, c_val, (0, 1))
            add_trig(p0, qmul((-1, 1), qmul(c_val, zr)), qmul(c_val, zi))
        else:
            add_trig(p1, (0, 1), c_val)
            add_trig(p0, qmul((-1, 1), qmul(c_val, zi)), qmul((-1, 1), qmul(c_val, zr)))
    return f0, fa, fb


def verify_certificate(k_type, cert):
    N = cert["N"]
    D = cert["D"]
    Dq = cert["Dq"]
    Dr = cert["Dr"]
    a0 = qnorm(cert["a0"], D)
    am = [qnorm(v, D) for v in cert["am"]]
    bm = [qnorm(v, D) for v in cert["bm"]]
    cs = [qnorm(v, D) for v in cert["cs"]]
    meta = cert["meta"]

    s_lo = qnorm(1732050, 1000000)
    s_hi = qnorm(1732051, 1000000)
    assert 1732050 * 1732050 < 3 * (1000000 ** 2) < 1732051 * 1732051

    min_margin = None
    s_endpoints = [s_lo, s_hi] if k_type == 1 else [s_lo]
    for s_val in s_endpoints:
        f0, fa, fb = build_f_coeffs_exact(k_type, N, cs, meta, s_val)
        for sgn_name, sgn in [("minus", -1), ("plus", 1)]:
            ta0 = qadd(a0, qmul((sgn, 1), f0))
            tam = [qadd(am[i], qmul((sgn, 1), fa[i])) for i in range(N)]
            tbm = [qadd(bm[i], qmul((sgn, 1), fb[i])) for i in range(N)]
            m_val = verify_fejer_riesz_sos(
                ta0, tam, tbm, cert[f"q_{sgn_name}_re"], cert[f"q_{sgn_name}_im"], Dq
            )
            if min_margin is None or qgt(min_margin, m_val):
                min_margin = m_val

    S23 = (0, 1)
    for m in range(1, N + 1):
        rm = qnorm(cert["rm"][m - 1], Dr)
        lhs = qmul(rm, rm)
        rhs = qadd(qmul(am[m - 1], am[m - 1]), qmul(bm[m - 1], bm[m - 1]))
        assert qge(lhs, rhs), f"r_m^2 < a_m^2 + b_m^2 at m={m}"
        S23 = qadd(S23, qmul(rm, (m_23free(m), 1)))

    f0_ub = (0, 1)
    for s_val in s_endpoints:
        f0, fa, _ = build_f_coeffs_exact(k_type, N, cs, meta, s_val)
        val0 = f0
        for a_i in fa:
            val0 = qadd(val0, a_i)
        cand = qabs(val0)
        if qgt(cand, f0_ub):
            f0_ub = cand

    def cap_lb(A):
        num = qsub((1, 1), qdiv(f0_ub, (A, 1)))
        den = qadd(a0, qdiv(S23, (A, 1)))
        r = qdiv(num, den)
        return qmul(r, r)

    cap_inf = qdiv((1, 1), qmul(a0, a0))
    pi_ub = qnorm(3141593, 1000000)
    pi2_4_ub = qmul(qnorm(1, 4), qmul(pi_ub, pi_ub))
    assert qgt(qnorm(2467402, 1000000), pi2_4_ub)

    A_24 = next(A for A in range(5, 2000, 2) if A % 3 != 0 and qgt(cap_lb(A), qnorm(24, 10)))
    A_wall = next(A for A in range(5, 2000, 2) if A % 3 != 0 and qgt(cap_lb(A), qnorm(2467402, 1000000)))
    A_30 = next((A for A in range(5, 2000, 2) if A % 3 != 0 and qgt(cap_lb(A), (3, 1))), None)

    return {
        "a0": a0,
        "min_margin": min_margin,
        "S23": S23,
        "f0_ub": f0_ub,
        "cap_inf": cap_inf,
        "cap_1024": cap_lb(1024),
        "A_24": A_24,
        "A_wall": A_wall,
        "A_30": A_30,
    }


def main():
    sha = ast_purity_audit(__file__)
    checked_A, checked_cyclo = verify_23_smooth_algebra()
    r0 = verify_certificate(0, CERT_P0)
    r12 = verify_certificate(1, CERT_P12)

    assert qgt(r0["cap_inf"], qnorm(278, 100))
    assert qgt(r0["cap_1024"], qnorm(276, 100))
    assert r0["A_24"] == 71 and r0["A_wall"] == 85
    assert qgt(r12["cap_inf"], qnorm(324, 100))
    assert qgt(r12["cap_1024"], qnorm(321, 100))
    assert r12["A_24"] == 23 and r12["A_wall"] == 29 and r12["A_30"] == 95

    print("=== ROUND 298 PURE-INTEGER VERIFICATION SUMMARY ===")
    print(f"AST purity audit       : PASS (zero float/complex/forbidden imports)")
    print(f"Script SHA-256         : {sha}")
    print(f"{2,3}-smooth algebra   : PASS ({checked_A} moduli A in {{5..35}}, {checked_cyclo} cyclotomic-ring unit-invariance proofs)")
    print(f"Eigenspace P0    (N=36): a0={qfmt_dec(r0['a0'], 4)}, min_SOS_margin={qfmt_dec(r0['min_margin'], 6)}, S_23'={qfmt_dec(r0['S23'], 4)}, |f(0)|<={qfmt_dec(r0['f0_ub'], 4)}")
    print(f"  P0    capacity bounds: asymp={qfmt_dec(r0['cap_inf'], 6)} (>2.78), @1024={qfmt_dec(r0['cap_1024'], 6)} (>2.76)")
    print(f"  P0    odd 3nmidA cuts: >2.4 at A>={r0['A_24']}, >pi^2/4 at A>={r0['A_wall']}")
    print(f"Eigenspace P1/P2 (N=36): a0={qfmt_dec(r12['a0'], 4)}, min_SOS_margin={qfmt_dec(r12['min_margin'], 6)}, S_23'={qfmt_dec(r12['S23'], 4)}, |f(0)|<={qfmt_dec(r12['f0_ub'], 4)}")
    print(f"  P1/P2 capacity bounds: asymp={qfmt_dec(r12['cap_inf'], 6)} (>3.24 > 3.0), @1024={qfmt_dec(r12['cap_1024'], 6)} (>3.21 > 3.0)")
    print(f"  P1/P2 odd 3nmidA cuts: >2.4 at A>={r12['A_24']}, >pi^2/4 at A>={r12['A_wall']}, >3.0 at A>={r12['A_30']}")
    print("OVERALL STATUS         : PASS")


if __name__ == "__main__":
    main()
