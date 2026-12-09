#!/usr/bin/env python3
"""
Standalone symbolic and numerical verification for Round 45:
Open Structural, Spectral, Concentration-Moment, and General-N Energy-Dissipation
Problems for HSWEMED (Parvin, Samaey, and Koellermeier, arXiv:2505.22278v3).

Test Suites:
  1. Theorem 1: Universal Odd-N 2x2 Jordan Block & Density-Contrast Dichotomy
  2. Theorem 2: Global SPD Symmetrizer D_2 for A_2 & Even-N Invertibility
  3. Theorem 3: Vertical Concentration-Moment Extension (M >= 1), Breakdown & Restoration
  4. Theorem 4: General-N Dissipative Energy Balance for All N >= 0
"""

import numpy as np
import sympy as sp


def build_A2(N, alpha1):
    """Build the N x N moment-coupling block A_2 (0-indexed: i=0..N-1 corresponds to alpha_{i+1})."""
    A2 = sp.zeros(N, N)
    for j in range(N):
        if j > 0:
            # aCoeff a1 j = j / (2j + 1) * alpha1
            A2[j, j - 1] = sp.Rational(j, 2 * j + 1) * alpha1
        if j + 1 < N:
            # cCoeff a1 j = (j + 3) / (2j + 5) * alpha1
            A2[j, j + 1] = sp.Rational(j + 3, 2 * j + 5) * alpha1
    return A2


def build_AED(N, gh, um, alpha1, cm, beta, dh, dq, dc):
    """Build the (N+4) x (N+4) HSWEMED matrix A_tilde_ED(W) in state (h, u, alpha_1..alpha_N, c, z)."""
    dim = N + 4
    M = sp.zeros(dim, dim)
    # Row 0: h
    M[0, 1] = 1
    # Row 1: u
    M[1, 0] = gh - um**2 - alpha1**2 / 3 - gh * cm * beta
    M[1, 1] = 2 * um
    if N >= 1:
        M[1, 2] = sp.Rational(2, 3) * alpha1
    M[1, N + 2] = gh * beta
    M[1, N + 3] = gh
    # Rows 2..N+1: alpha_1..alpha_N
    A2 = build_A2(N, alpha1)
    if N >= 1:
        M[2, 0] = -2 * alpha1 * um - gh * cm * beta
        M[2, 1] = 2 * alpha1
        M[2, N + 2] = gh * beta
    if N >= 2:
        M[3, 0] = -sp.Rational(2, 3) * alpha1**2
    for j in range(N):
        M[2 + j, 2 + j] = um
        for k in range(N):
            M[2 + j, 2 + k] += A2[j, k]
    # Row N+2: c
    M[N + 2, 0] = -cm * um
    M[N + 2, 1] = cm
    M[N + 2, N + 2] = um
    # Row N+3: z
    M[N + 3, 0] = dh
    M[N + 3, 1] = dq
    for j in range(N):
        M[N + 3, 2 + j] = dq
    M[N + 3, N + 2] = dc
    return M


def test_theorem_1():
    print("=== Test Suite 1: Theorem 1 (Odd-N 2x2 Jordan Block & Dichotomy) ===")
    gh, um, alpha1, cm, beta, dh, dq, dc = sp.symbols(
        'gh um alpha1 cm beta dh dq dc', real=True, nonzero=True
    )

    for k in range(4):
        N = 2 * k + 1
        A2 = build_A2(N, alpha1)
        # Alternating null vector
        w = [sp.Integer(1), sp.Integer(0)]
        for m in range(N - 2):
            a_m1 = sp.Rational(m + 1, 2 * (m + 1) + 1) * alpha1
            c_m1 = sp.Rational(m + 4, 2 * (m + 1) + 5) * alpha1
            w.append(-(a_m1 / c_m1) * w[m])
        v_alt = sp.Matrix(w[:N])
        assert sp.simplify(A2 * v_alt) == sp.zeros(N, 1), f"A2*v_alt != 0 for N={N}"

        # Full A_tilde_ED at numeric generic parameters
        M_num = build_AED(N, sp.Rational(98, 10), sp.Rational(3, 2), sp.Rational(1, 2),
                          sp.Rational(1, 10), sp.Rational(1, 5), sp.Rational(-1, 10),
                          sp.Rational(1, 4), sp.Rational(1, 8))
        shift = M_num - sp.Rational(3, 2) * sp.eye(N + 4)
        null_dim = len(shift.nullspace())
        # Algebraic multiplicity >= 2 (since 0 in sigma(A2)), geometric multiplicity == 1
        char_poly = M_num.charpoly(sp.Symbol('lam')).as_expr()
        lam = sp.Symbol('lam')
        alg_mult = sp.degree(sp.gcd(char_poly, (lam - sp.Rational(3, 2))**2))
        assert alg_mult >= 2, f"Expected alg_mult >= 2 for N={N}, got {alg_mult}"
        assert null_dim == 1, f"Expected geom_mult == 1 for N={N}, got {null_dim}"

        # Constant density beta=0, dc=0 restores second eigenvector e_c
        M_const = build_AED(N, gh, um, alpha1, cm, 0, dh, dq, 0)
        e_c = sp.zeros(N + 4, 1)
        e_c[N + 2, 0] = 1
        assert sp.simplify(M_const * e_c - um * e_c) == sp.zeros(N + 4, 1)
        print(f"  [PASS] N={N} (k={k}): A2*v_alt=0, alg_mult(u_m)>={alg_mult}, geom_mult(u_m)=1, e_c restored at beta=dc=0")


def test_theorem_2():
    print("=== Test Suite 2: Theorem 2 (SPD Symmetrizer D_2 & Even-N Invertibility) ===")
    alpha1 = sp.Symbol('alpha1', real=True, nonzero=True)

    for N in range(1, 9):
        A2 = build_A2(N, alpha1)
        D2 = sp.diag(*[sp.Rational((j + 1) * (j + 2), 2 * j + 3) for j in range(N)])
        DA = sp.simplify(D2 * A2)
        assert DA == DA.T, f"D2*A2 not symmetric for N={N}"
        if N % 2 == 0:
            det_val = sp.factor(A2.det())
            assert det_val != 0, f"det(A2) == 0 for even N={N}"
            print(f"  [PASS] N={N} (even): D2 > 0, (D2*A2)^T = D2*A2, det(A2) = {det_val}")
        else:
            assert A2.det() == 0, f"det(A2) != 0 for odd N={N}"
            print(f"  [PASS] N={N} (odd):  D2 > 0, (D2*A2)^T = D2*A2, det(A2) = 0")


def test_theorem_3():
    print("=== Test Suite 3: Theorem 3 (Concentration Moments, Breakdown & Regularization) ===")
    alpha1, delta = sp.symbols('alpha1 delta', real=True)

    # 1. W_conc symmetrization of C_conc for M = 0..6
    for M in range(7):
        C = sp.zeros(M + 1, M + 1)
        for k in range(M + 1):
            if k > 0:
                C[k, k - 1] = sp.Rational(k, 2 * k - 1) * alpha1
            if k + 1 < M + 1:
                C[k, k + 1] = sp.Rational(k + 1, 2 * k + 3) * alpha1
        W = sp.diag(*[sp.Rational(1, 2 * k + 1) for k in range(M + 1)])
        WC = sp.simplify(W * C)
        assert WC == WC.T, f"W_conc * C_conc not symmetric for M={M}"
        if M % 2 == 1:
            det_C = sp.factor(C.det())
            assert det_C != 0, f"det(C_conc) == 0 for odd M={M}"

    # 2. Legendre integrals in Appendix A.3 Eq. (104)
    zeta, s = sp.symbols('zeta s')
    # Shifted Legendre polynomials on [0, 1] with phi_k(0) = 1
    phi0 = sp.Integer(1)
    phi1 = 1 - 2 * zeta
    phi2 = 6 * zeta**2 - 6 * zeta + 1
    A_110 = sp.integrate(phi1 * phi1 * phi0, (zeta, 0, 1)) * 3  # normalized by (2*1+1) = 3
    V_10 = sp.integrate(sp.integrate(phi1.subs(zeta, s), (s, 0, zeta)) * sp.diff(phi1, zeta), (zeta, 0, 1)) * 3
    assert sp.simplify(A_110 + V_10) == 0, f"A_110 + V_10 = {A_110 + V_10}"
    # Hydrostatic pressure coupling C_{j,1} = int_0^1 (int_zeta^1 phi_1(s) ds) phi_j(zeta) dzeta
    I1 = sp.integrate(phi1.subs(zeta, s), (s, zeta, 1))
    C01 = 1 * sp.integrate(I1 * phi0, (zeta, 0, 1))
    C21 = 5 * sp.integrate(I1 * phi2, (zeta, 0, 1))
    assert C01 == sp.Rational(-1, 6) and C21 == sp.Rational(1, 6), (C01, C21)

    # 3. Unregularized (N=1, M=1) small-shear cubic discriminant
    mu = sp.Symbol('mu')
    cubic = mu**3 - (delta / 6) * mu**2 - sp.Rational(1, 3) * (1 - delta / 2) * mu + delta / 9
    disc_sym = sp.factor(sp.discriminant(cubic, mu))
    disc_closed = (11 * delta**4 - 300 * delta**3 - 420 * delta**2 - 864 * delta + 576) / 3888
    assert sp.simplify(disc_sym - disc_closed) == 0

    assert disc_closed.subs(delta, 0) > 0
    assert disc_closed.subs(delta, sp.Rational(1, 2)) == sp.Rational(35, 62208) > 0
    assert disc_closed.subs(delta, sp.Rational(3, 5)) < 0
    for d_test in np.linspace(0.6, 1.0, 21):
        val = float(disc_closed.subs(delta, d_test))
        assert val < 0, f"Expected negative discriminant at delta={d_test}, got {val}"
        roots = np.roots([1.0, -d_test / 6.0, -(1.0 - d_test / 2.0) / 3.0, d_test / 9.0])
        assert np.max(np.abs(np.imag(roots))) > 1e-4, f"Expected complex roots at delta={d_test}"

    # Find exact numerical threshold delta_crit
    roots_num = [r for r in np.roots([11, -300, -420, -864, 576]) if np.isreal(r) and 0 < r.real < 1]
    delta_crit = float(roots_num[0].real)
    print(f"  [PASS] W_conc C_conc symmetric for M=0..6; C_01=-1/6, C_21=1/6; odd-M ker(C_conc)={{0}}")
    print(f"  [PASS] (N=1,M=1) cubic discriminant verified: delta_crit = {delta_crit:.7f}, Delta(1/2) > 0, Delta([0.6,1]) < 0")


def test_theorem_4():
    print("=== Test Suite 4: Theorem 4 (General-N Energy Balance & Dissipation) ===")
    zeta = sp.Symbol('zeta')
    # Build shifted Legendre polynomials phi_0..phi_5 on [0, 1]
    phis = [sp.Integer(1)]
    for j in range(1, 6):
        p = sp.diff((zeta**2 - zeta)**j, zeta, j) / sp.factorial(j)
        phis.append(sp.expand(p))
    # Verify orthogonality int_0^1 phi_j phi_k dzeta = delta_{jk} / (2j+1)
    for j in range(6):
        for k in range(6):
            val = sp.integrate(phis[j] * phis[k], (zeta, 0, 1))
            expected = sp.Rational(1, 2 * j + 1) if j == k else 0
            assert val == expected

    # Verify viscous integral formula int_0^1 (d_zeta u_tilde)^2 dzeta = sum c_m^2 / (2m+1) for N=1..5
    rng = np.random.default_rng(42)
    for N in range(1, 6):
        alphas = sp.symbols(f'a1:{N+1}')
        u_tilde = sum(alphas[j] * phis[j + 1] for j in range(N))
        du = sp.diff(u_tilde, zeta)
        visc_exact = sp.expand(sp.integrate(du**2, (zeta, 0, 1)))
        # Project du onto phi_0..phi_{N-1}
        c_ms = [
            2 * (2 * m + 1) * sum(alphas[j] for j in range(m, N) if (j - m) % 2 == 0)
            for m in range(N)
        ]
        visc_formula = sp.expand(sum(sp.Rational(1, 2 * m + 1) * c_ms[m]**2 for m in range(N)))
        assert sp.simplify(visc_exact - visc_formula) == 0, f"Viscous formula mismatch at N={N}"

        # Random numerical check of E_N >= 0 and D_fric + D_visc <= 0
        subs_map = {alphas[j]: float(rng.normal()) for j in range(N)}
        h, g, hb, um, eps, nu = 1.5, 9.81, 0.2, 1.2, 0.03, 0.01
        E_N = 0.5 * h * (um**2 + sum(subs_map[alphas[j]]**2 / (2 * j + 3) for j in range(N))) + 0.5 * g * h**2 + g * h * hb
        ub = um + sum(subs_map[alphas[j]] for j in range(N))
        D_fric = -eps * abs(ub) * ub**2
        D_visc = -(nu / h) * float(visc_formula.subs(subs_map))
        assert E_N >= 0 and D_fric <= 0 and D_visc <= 0 and (D_fric + D_visc) <= 0
    print("  [PASS] Exact viscous L^2 sum-of-squares verified for N=1..5; E_N >= 0 and D_fric + D_visc <= 0")


if __name__ == "__main__":
    test_theorem_1()
    test_theorem_2()
    test_theorem_3()
    test_theorem_4()
    print("\nALL 4/4 TEST SUITES PASSED!")
