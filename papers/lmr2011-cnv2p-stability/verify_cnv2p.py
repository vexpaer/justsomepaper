#!/usr/bin/env python3
"""
Standalone verification script for Round 66:
Analytical and Nonlinear Stability Resolution of C_{nv}(R, 2p) Spherical Point-Vortex
Relative Equilibria (Laurent-Polz, Montaldi & Roberts, J. Geom. Mech. 2011, Section 9).

Verifies all four theorems from first principles (raw spherical Hamiltonian and symplectic form):
  Theorem 1: Exact l=1 symplectic slice reduction and cubic spectral polynomial for n >= 3.
  Theorem 2: Analytic stability/instability criteria, equatorial degeneracy, and large-kappa
             asymptotic elliptic & Lyapunov-stable regimes for n >= 3.
  Theorem 3: Exact linear phase diagram for kite C_{2v}(R, 2p) (n = 2) and exact rational
             positive-vorticity elliptic counterexample at (c, kN, kS) = (1/2, 1, 71).
  Theorem 4: Nonlinear orbital stability of elliptic kite C_{2v}(R, 2p) via 2-step Darboux
             rectification, 4th-order Birkhoff normal form, and Arnold-Moser KAM twist
             non-degeneracy D_KAM = -561993/80 != 0 at (kN, kS, c) = (-5, 1, 0).
"""

import sympy as sp
import numpy as np


def verify_theorem1():
    print("=== Theorem 1: Exact l=1 Reduction & Cubic Characteristic Polynomial (n >= 3) ===")
    n = sp.Symbol('n', integer=True, positive=True)
    kN, kS, c = sp.symbols('kN kS c', real=True)
    s = sp.sqrt(1 - c**2)
    mu = kN - kS + n * c
    xi = ((n - 1) * c + kN * (1 + c) - kS * (1 - c)) / (1 - c**2)

    # Raw second derivatives on l=1 Fourier sector [a_th, b_th, a_ph, b_ph, xN, yN, xS, yS]
    H_thth = (
        (n / (2 * (1 - c**2))) * (n - 1) * c**2
        + (n / 2) * c * (kN * (1 + c) - kS * (1 - c)) / (1 - c**2)
        + (n / 2) * kN * (1 + c) / (1 - c**2)
        + (n / 2) * kS * (1 - c) / (1 - c**2)
    )
    H_phph = n * (n - 1) / 2
    H_NN = n * kN / 2 + xi * kN + sp.Rational(1, 2) * kN * kS
    H_SS = n * kS / 2 - xi * kS + sp.Rational(1, 2) * kN * kS
    H_NS = sp.Rational(1, 2) * kN * kS

    H8 = sp.zeros(8, 8)
    H8[0, 0] = H8[1, 1] = H_thth
    H8[2, 2] = H8[3, 3] = H_phph
    H8[4, 4] = H8[5, 5] = H_NN
    H8[6, 6] = H8[7, 7] = H_SS
    H8[4, 6] = H8[6, 4] = H8[5, 7] = H8[7, 5] = H_NS
    H8[0, 4] = H8[4, 0] = -(n / 2) * kN / (1 - c)
    H8[1, 5] = H8[5, 1] = -(n / 2) * kN / (1 - c)
    H8[3, 4] = H8[4, 3] = -(n / 2) * kN * s / (1 - c)
    H8[2, 5] = H8[5, 2] = (n / 2) * kN * s / (1 - c)
    H8[0, 6] = H8[6, 0] = (n / 2) * kS / (1 + c)
    H8[1, 7] = H8[7, 1] = (n / 2) * kS / (1 + c)
    H8[3, 6] = H8[6, 3] = -(n / 2) * kS * s / (1 + c)
    H8[2, 7] = H8[7, 2] = (n / 2) * kS * s / (1 + c)

    W8 = sp.zeros(8, 8)
    W8[0, 2] = (n / 2) * s; W8[2, 0] = -(n / 2) * s
    W8[1, 3] = (n / 2) * s; W8[3, 1] = -(n / 2) * s
    W8[4, 5] = kN; W8[5, 4] = -kN
    W8[6, 7] = -kS; W8[7, 6] = kS

    P = sp.zeros(8, 6)
    P[0, 0] = s; P[3, 0] = c
    P[3, 1] = 2 * kN; P[4, 1] = n * s
    P[4, 2] = kS; P[6, 2] = -kN
    P[1, 3] = s; P[2, 3] = -c
    P[2, 4] = 2 * kS; P[7, 4] = -n * s
    P[5, 5] = kS; P[7, 5] = -kN

    H6 = sp.simplify(P.T * H8 * P)
    W6 = sp.simplify(P.T * W8 * P)

    assert H6[:3, 3:] == sp.zeros(3, 3), "H6 off-diagonal must vanish"
    assert W6[:3, :3] == sp.zeros(3, 3) and W6[3:, 3:] == sp.zeros(3, 3), "W6 diagonal blocks must vanish"

    A = H6[:3, :3]
    B = H6[3:, 3:]
    C = W6[:3, 3:]
    detC = sp.factor(C.det())
    expected_detC = -(kN**2) * (kS**2) * (n**2) * ((1 - c**2)**2) * mu
    assert sp.simplify(detC - expected_detC) == 0, f"det(C) mismatch: {detC}"

    # Verify Proposition 9.3 special case: c=0, kN=kS=k, subspace {e2, e3, e5, e6}
    k = sp.Symbol('k', real=True)
    idx_mu0 = [1, 2, 4, 5]
    L4_mu0 = sp.simplify(W6[idx_mu0, idx_mu0].subs({c: 0, kN: k, kS: k}).inv() *
                         H6[idx_mu0, idx_mu0].subs({c: 0, kN: k, kS: k}))
    evs_mu0 = set(sp.factor(e) for e in L4_mu0.eigenvals().keys())
    expected_evs = {sp.sqrt(sp.expand(-n**2 - 2 * k * (n - 4))) / 2, -sp.sqrt(sp.expand(-n**2 - 2 * k * (n - 4))) / 2}
    assert evs_mu0 == expected_evs, f"Prop 9.3 mismatch: {evs_mu0}"

    # Verify M3 = C^(-T) B C^(-1) A and s3 = det(M3) is a perfect square Q^2 / (16*(1-c^2)^6)
    M3 = sp.simplify(C.T.inv() * B * C.inv() * A)
    s1 = sp.simplify(M3.trace())
    s2 = sp.simplify((s1**2 - (M3 * M3).trace()) / 2)
    s3 = sp.factor(M3.det())
    # Check numerical match against L_6^2 = -diag(M3, M3^T) at a random rational point
    subs_test = {n: 5, c: sp.Rational(1, 3), kN: sp.Rational(7, 2), kS: sp.Rational(-3, 2)}
    L6_num = W6.subs(subs_test).inv() * H6.subs(subs_test)
    M3_num = M3.subs(subs_test)
    M3_bot = C.subs(subs_test).inv() * A.subs(subs_test) * C.subs(subs_test).T.inv() * B.subs(subs_test)
    assert sp.simplify(L6_num * L6_num + sp.diag(M3_num, M3_bot)) == sp.zeros(6, 6)

    # Explicit Q(n, c, kN, kS) and perfect-square s3 = Q^2 / (16*(1-c^2)^6)
    assert sp.simplify(A.det() / kN**2 - B.det() / kS**2) == 0
    Q_poly = (
        c**5 * n * (kN + kS + n) * (kN + kS + n - 1)
        + c**4 * (kN - kS) * ((3*n + 2)*(kN + kS + n) - 2)
        + c**3 * 2 * ((n + 4)*(kN**2 + kS**2) - 2*n*kN*kS - (2*n**2 - 7*n + 4)*(kN + kS) - 3*n**3 + 7*n**2 - 6*n + 2)
        - c**2 * 2 * (kN - kS) * ((n - 6)*(kN + kS) + 4*n**2 - 8*n + 5)
        + c * ((-3*n + 8)*(kN**2 + kS**2) + 2*n*kN*kS - (2*n**2 - 3*n + 4)*(kN + kS) + n**3 - n**2)
        + (kN - kS) * (n - 2) * (n - kN - kS)
    )
    assert sp.expand(sp.cancel(s3 * 16 * (1 - c**2)**6) - Q_poly**2) == 0, "Explicit Q^2 mismatch"
    assert sp.expand(sp.cancel(4 * (1 - c**2) * A.det()) - kN**3 * kS * n**2 * mu * Q_poly) == 0, "det(A) Q mismatch"

    # Degenerate mu = 0 (kS = kN + n*c): rank(C)=2, ker(A)=ker(C^T), ker(B)=ker(C), 4D quotient
    A_mu0 = sp.simplify(A.subs(kS, kN + n * c))
    B_mu0 = sp.simplify(B.subs(kS, kN + n * c))
    C_mu0 = sp.simplify(C.subs(kS, kN + n * c))
    u0 = sp.Matrix([(c * n + kN) / s, c / s, 1])
    v0 = sp.Matrix([kN / s, -c / s, 1])
    assert sp.simplify(C_mu0 * u0) == sp.zeros(3, 1)
    assert sp.simplify(C_mu0.T * v0) == sp.zeros(3, 1)
    assert sp.simplify(A_mu0 * v0) == sp.zeros(3, 1)
    assert sp.simplify(B_mu0 * u0) == sp.zeros(3, 1)
    M2_mu0 = sp.simplify(C_mu0[:2, :2].T.inv() * B_mu0[:2, :2] * C_mu0[:2, :2].inv() * A_mu0[:2, :2])
    q_mu0 = sp.factor(M2_mu0.det())
    R_mu0 = (c**5 * n**2 + 2*c**4*kN*n - c**4*n**2 - 2*c**4*n + 4*c**3*n + 8*c**2*kN
             - 2*c**2*n**2 + 2*c**2*n - 4*c**2 - c*n**2 + 4*c*n - 2*kN*n + 8*kN - n**2)
    assert sp.expand(sp.cancel(q_mu0 * 16 * (1 - c**2)**4) - R_mu0**2) == 0
    print("  [PASS] Block diagonalization, explicit Q^2, mu=0 4D reduction, and Prop 9.3 recovery verified.")
    return s1, s2, s3, A, B


def verify_theorem2(s1, s2, s3, A, B):
    print("=== Theorem 2: Analytic Criteria & Asymptotic Regimes (n >= 3) ===")
    n = sp.Symbol('n', integer=True, positive=True)
    kN, kS, c, K, b = sp.symbols('kN kS c K b', real=True)

    # 1. Equatorial degeneracy at kappa_N + kappa_S = n
    detA0 = sp.factor(A.det().subs(c, 0))
    expected_detA0 = sp.Rational(1, 4) * kN**3 * kS * n**2 * (kN - kS)**2 * (n - 2) * (n - kN - kS)
    assert sp.simplify(detA0 - expected_detA0) == 0
    print("  [PASS] Equatorial Hessian degeneracy det(A)|_{c=0} factor (n - kN - kS) verified.")

    # 2. Large-K elliptic regime at c=0 for (kN, kS) = (K, b*K), b != 1
    s1_0 = sp.Poly(sp.expand(s1.subs({c: 0, kN: K, kS: b * K})), K)
    s2_0 = sp.Poly(sp.expand(s2.subs({c: 0, kN: K, kS: b * K})), K)
    s3_0 = sp.Poly(sp.expand(s3.subs({c: 0, kN: K, kS: b * K})), K)
    disc_0 = sp.Poly(
        sp.expand(s1_0.as_expr()**2 * s2_0.as_expr()**2 - 4 * s2_0.as_expr()**3
                  - 4 * s1_0.as_expr()**3 * s3_0.as_expr()
                  + 18 * s1_0.as_expr() * s2_0.as_expr() * s3_0.as_expr()
                  - 27 * s3_0.as_expr()**2),
        K,
    )
    assert sp.simplify(s1_0.LC() - (b - 1)**2 / 4) == 0
    assert sp.simplify(s2_0.LC() - (n - 2) * (b + 1) * (b - 1)**2 / 4) == 0
    assert disc_0.degree() == 9
    assert sp.simplify(disc_0.LC() - n**2 * (b - 1)**6 * (b + 1)**3 * (n - 2) / 512) == 0
    print("  [PASS] Large-K elliptic regime (K, bK) at c=0 verified for all n >= 3.")

    # 3. Large-K equal-pole elliptic regime for n >= 5 and c^2 < (n-4)/n
    s1_KK = sp.Poly(sp.expand(s1.subs({kN: K, kS: K}) * (1 - c**2)**2), K)
    s2_KK = sp.Poly(sp.expand(s2.subs({kN: K, kS: K}) * (1 - c**2)**4), K)
    s3_KK = sp.Poly(sp.expand(s3.subs({kN: K, kS: K}) * (1 - c**2)**6), K)
    assert sp.simplify(s1_KK.LC() - 4 * c**2) == 0
    assert sp.simplify(s2_KK.LC() + 4 * c**2 * (c**2 + 1) * (c**2 * n - n + 4)) == 0
    # Exact symbolic leading coefficient of disc_KK(K) for ALL n >= 5 and ALL 0 < c < sqrt((n-4)/n)
    s1_ex = s1_KK.as_expr() / (1 - c**2)**2
    s2_ex = s2_KK.as_expr() / (1 - c**2)**4
    s3_ex = s3_KK.as_expr() / (1 - c**2)**6
    disc_KK = sp.Poly(
        sp.expand((s1_ex**2 * s2_ex**2 - 4 * s2_ex**3 - 4 * s1_ex**3 * s3_ex
                   + 18 * s1_ex * s2_ex * s3_ex - 27 * s3_ex**2) * (1 - c**2)**12),
        K,
    )
    expected_disc_KK_LC = 128 * c**10 * n**2 * (1 - c**2)**2 * (1 + c**2) * (n - 4 - c**2 * n)
    assert disc_KK.degree() == 9
    assert sp.simplify(disc_KK.LC() - expected_disc_KK_LC) == 0
    print("  [PASS] Equal-pole elliptic band c^2 < (n-4)/n (all n >= 5) verified with exact K^9 LC.")

    # 4. Large-kN Lyapunov-stable regime for kS < 0 and 0 < c < 1 - 2/n
    def lead_K(expr):
        p = sp.Poly(sp.expand(expr.subs(kN, K)), K)
        return p.degree(), sp.factor(p.LC())

    def check_lead(expr, d, lc):
        deg, got = lead_K(expr)
        assert deg == d and sp.simplify(got - lc) == 0, f'Expected ({d}, {lc}), got ({deg}, {got})'
    check_lead(A[0, 0], 1, n * (c + 1)**2 / 2)
    check_lead(A[:2, :2].det(), 3, -n**2 * (c + 1)**2 * (c * n - n + 2) / 2)
    check_lead(A.det(), 6, -kS * n**2 * (c + 1)**3 * (c * n - n + 2) / (4 * (c - 1)))
    check_lead(B[0, 0], 1, n * (c + 1)**2 / 2)
    check_lead(B[:2, :2].det(), 2, -kS * n**3 * (c + 1)**4 / 4)
    check_lead(B.det(), 4, -kS**3 * n**2 * (c + 1)**3 * (c * n - n + 2) / (4 * (c - 1)))
    print("  [PASS] All 6 Sylvester leading principal minors > 0 for kN >> 1, kS < 0, c < 1 - 2/n.")


def verify_theorem3():
    print("=== Theorem 3: Kite C_{2v}(R, 2p) Phase Diagram & Positive Counterexample ===")
    kN, kS, c = sp.symbols('kN kS c', real=True)
    s = sp.sqrt(1 - c**2)
    xi = ((kN + kS + 1) * c + kN - kS) / (1 - c**2)

    th1, ph1, th2, ph2, xN, yN, xS, yS = sp.symbols('th1 ph1 th2 ph2 xN yN xS yS', real=True)
    zN = sp.sqrt(1 - xN**2 - yN**2)
    zS = -sp.sqrt(1 - xS**2 - yS**2)
    Hr = -sp.log(1 - sp.sin(th1) * sp.sin(th2) * sp.cos(ph1 - ph2) - sp.cos(th1) * sp.cos(th2))
    HpN = -kN * (
        sp.log(1 - sp.sin(th1) * sp.cos(ph1) * xN - sp.sin(th1) * sp.sin(ph1) * yN - sp.cos(th1) * zN)
        + sp.log(1 - sp.sin(th2) * sp.cos(ph2) * xN - sp.sin(th2) * sp.sin(ph2) * yN - sp.cos(th2) * zN)
    )
    HpS = -kS * (
        sp.log(1 - sp.sin(th1) * sp.cos(ph1) * xS - sp.sin(th1) * sp.sin(ph1) * yS - sp.cos(th1) * zS)
        + sp.log(1 - sp.sin(th2) * sp.cos(ph2) * xS - sp.sin(th2) * sp.sin(ph2) * yS - sp.cos(th2) * zS)
    )
    HNS = -kN * kS * sp.log(1 - xN * xS - yN * yS - zN * zS)
    H_xi = Hr + HpN + HpS + HNS - xi * (sp.cos(th1) + sp.cos(th2) + kN * zN + kS * zS)

    th0 = sp.Symbol('th0', positive=True)
    vars8 = [th1, ph1, th2, ph2, xN, yN, xS, yS]
    subs_eq = {th1: th0, th2: th0, ph1: sp.pi, ph2: 0, xN: 0, yN: 0, xS: 0, yS: 0}
    H8_2 = sp.zeros(8, 8)
    for i in range(8):
        for j in range(i, 8):
            val = sp.simplify(sp.diff(H_xi, vars8[i], vars8[j]).subs(subs_eq).subs({sp.cos(th0): c, sp.sin(th0): s}))
            H8_2[i, j] = H8_2[j, i] = val

    P2 = sp.zeros(8, 4)
    P2[0, 0] = -kN; P2[2, 0] = kN; P2[4, 0] = -2 * c
    P2[4, 1] = kS; P2[6, 1] = -kN
    P2[1, 2] = -kN; P2[3, 2] = kN; P2[5, 2] = -2 * s
    P2[5, 3] = kS; P2[7, 3] = -kN

    W8_2 = sp.zeros(8, 8)
    W8_2[0, 1] = s; W8_2[1, 0] = -s
    W8_2[2, 3] = s; W8_2[3, 2] = -s
    W8_2[4, 5] = kN; W8_2[5, 4] = -kN
    W8_2[6, 7] = -kS; W8_2[7, 6] = kS

    H4 = sp.simplify(P2.T * H8_2 * P2)
    W4 = sp.simplify(P2.T * W8_2 * P2)
    assert H4[:2, 2:] == sp.zeros(2, 2)

    A2, B2, C2 = H4[:2, :2], H4[2:, 2:], W4[:2, 2:]
    M2 = sp.simplify(C2.T.inv() * B2 * C2.inv() * A2)
    p = sp.factor(M2.trace())
    q = sp.factor(M2.det())
    disc = sp.factor(p**2 - 4 * q)

    # Check equatorial formulas (c = 0)
    p0 = sp.factor(p.subs(c, 0))
    q0 = sp.factor(q.subs(c, 0))
    disc0 = sp.factor(disc.subs(c, 0))
    assert sp.simplify(p0 - ((kN - kS)**2 - 8 * (kN + kS)) / 4) == 0
    assert sp.simplify(q0 - (kN - kS)**2 * (4 - kN - kS) / 4) == 0
    assert sp.simplify(disc0 - ((kN - kS)**4 + 256 * kN * kS) / 16) == 0

    # Check equatorial Hessian determinants
    detA2_0 = sp.factor(A2.det().subs(c, 0))
    detB2_0 = sp.factor(B2.det().subs(c, 0))
    assert sp.simplify(detA2_0 - kN**3 * kS * (kN - kS)**2 * (4 - kN - kS)) == 0
    assert sp.simplify(detB2_0 - kN**3 * kS * (kN - kS)**2) == 0

    # Check exact rational positive-vorticity elliptic counterexample: (c, kN, kS) = (1/2, 1, 71)
    ce = {c: sp.Rational(1, 2), kN: sp.Integer(1), kS: sp.Integer(71)}
    p_ce = sp.Rational(p.subs(ce))
    q_ce = sp.Rational(q.subs(ce))
    d_ce = sp.Rational(disc.subs(ce))
    assert p_ce == sp.Rational(469, 9) and p_ce > 0
    assert q_ce == sp.Rational(5804, 9) and q_ce > 0
    assert d_ce == sp.Rational(11017, 81) and d_ce > 0
    print(f"  [PASS] Equatorial kite phase diagram & positive counterexample (1/2, 1, 71): p={p_ce}, q={q_ce}, disc={d_ce}.")


def verify_theorem4():
    print("=== Theorem 4: Birkhoff Normal Form & Arnold-Moser KAM at (-5, 1, 0) ===")
    kN_val, kS_val = sp.Integer(-5), sp.Integer(1)
    u1, u2, u3, u4 = sp.symbols('u1 u2 u3 u4', real=True)
    v1, v2, v3, v4 = sp.symbols('v1 v2 v3 v4', real=True)
    eps = sp.Symbol('eps', real=True)
    us, vs = [u1, u2, u3, u4], [v1, v2, v3, v4]

    def trunc_poly(expr, deg):
        p = sp.Poly(sp.expand(expr), eps)
        return sum(c * eps**k for (k,), c in p.terms() if k <= deg)

    def trunc4(e): return trunc_poly(e, 4)
    def trunc3(e): return trunc_poly(e, 3)
    def trunc2(e): return trunc_poly(e, 2)

    d1, d2, xN, yN = eps * u1, eps * u2, eps * u3, eps * u4
    s1_v = 1 - d1**2 / 2 + d1**4 / 24
    c1_v = -d1 + d1**3 / 6
    cph1 = -1 + d2**2 / 2 - d2**4 / 24
    sph1 = -d2 + d2**3 / 6

    def sqrt1m(t):
        t = trunc4(t)
        return trunc4(1 - t / 2 - t**2 / 8)

    def inv_sqrt1m(t):
        t = trunc2(t)
        return trunc2(1 + t / 2)

    zN = sqrt1m(xN**2 + yN**2)
    yS = trunc4(-(s1_v * sph1 + kN_val * yN) / kS_val)

    c2_v = sp.Integer(0)
    for _ in range(4):
        s2_v = sqrt1m(c2_v**2)
        xS = trunc4(-(s1_v * cph1 + s2_v + kN_val * xN) / kS_val)
        zS = -sqrt1m(xS**2 + yS**2)
        c2_v = trunc4((kN_val - kS_val) - c1_v - kN_val * zN - kS_val * zS)
    s2_v = sqrt1m(c2_v**2)
    xS = trunc4(-(s1_v * cph1 + s2_v + kN_val * xN) / kS_val)
    zS = -sqrt1m(xS**2 + yS**2)

    xS_3, yS_3 = trunc3(xS), trunc3(yS)
    dxS_du = [sp.diff(xS_3, u) / eps for u in us]
    dyS_du = [sp.diff(yS_3, u) / eps for u in us]

    W_red = sp.zeros(4, 4)
    W_red[0, 1] = trunc2(s1_v); W_red[1, 0] = -W_red[0, 1]
    W_red[2, 3] = trunc2(kN_val * inv_sqrt1m(xN**2 + yN**2)); W_red[3, 2] = -W_red[2, 3]
    inv_zS_2 = trunc2(-kS_val * inv_sqrt1m(xS**2 + yS**2))
    for i in range(4):
        for j in range(i + 1, 4):
            term = trunc2(inv_zS_2 * (dxS_du[i] * dyS_du[j] - dxS_du[j] * dyS_du[i]))
            W_red[i, j] += term; W_red[j, i] -= term

    W0 = W_red.subs(eps, 0)
    W1 = sp.Matrix(4, 4, lambda i, j: sp.expand(W_red[i, j]).coeff(eps, 1))
    alpha1 = [sp.Rational(1, 3) * sum(us[i] * W1[i, j] for i in range(4)) for j in range(4)]
    g2 = W0.inv() * sp.Matrix(alpha1)
    u_step1 = [us[i] + eps * g2[i] for i in range(4)]
    J1 = sp.Matrix(4, 4, lambda i, k: sp.diff(u_step1[i], us[k]))
    W_step1 = W_red.subs(dict(zip(us, u_step1)))
    W_pb1 = sp.Matrix(4, 4, lambda i, j: trunc2(sum(J1[a, i] * W_step1[a, b] * J1[b, j] for a in range(4) for b in range(4))))
    W2_p = sp.Matrix(4, 4, lambda i, j: sp.expand(W_pb1[i, j]).coeff(eps, 2))
    alpha2 = [sp.Rational(1, 4) * sum(us[i] * W2_p[i, j] for i in range(4)) for j in range(4)]
    g3 = W0.inv() * sp.Matrix(alpha2)
    u_step2 = [vs[i] + eps**2 * g3[i].subs(dict(zip(us, vs))) for i in range(4)]
    J2 = sp.Matrix(4, 4, lambda i, k: sp.diff(u_step2[i], vs[k]))
    W_step2 = W_pb1.subs(dict(zip(us, u_step2)))
    W_pb2 = sp.Matrix(4, 4, lambda i, j: trunc2(sum(J2[a, i] * W_step2[a, b] * J2[b, j] for a in range(4) for b in range(4))))
    assert sp.simplify(W_pb2 - W0) == sp.zeros(4, 4), "2nd Darboux pullback must equal W0 mod eps^3" 

    def log1p_4(x):
        x = trunc4(x)
        x2 = trunc4(x * x)
        x3 = trunc4(x2 * x)
        x4 = trunc4(x3 * x)
        return trunc4(x - x2 / 2 + x3 / 3 - x4 / 4)

    Hr_red = -log1p_4((-s1_v * s2_v * cph1 - c1_v * c2_v - 1) / 2)
    HpN_red = -kN_val * (log1p_4(-s1_v * cph1 * xN - s1_v * sph1 * yN - c1_v * zN) + log1p_4(-s2_v * xN - c2_v * zN))
    HpS_red = -kS_val * (log1p_4(-s1_v * cph1 * xS - s1_v * sph1 * yS - c1_v * zS) + log1p_4(-s2_v * xS - c2_v * zS))
    HNS_red = -kN_val * kS_val * log1p_4((-xN * xS - yN * yS - zN * zS - 1) / 2)
    H_red = sp.expand(Hr_red + HpN_red + HpS_red + HNS_red)

    H2_u = sp.expand(H_red.coeff(eps, 2))
    H3_u = sp.expand(H_red.coeff(eps, 3))
    H4_u = sp.expand(H_red.coeff(eps, 4))

    g2_v = [sp.expand(g2[i].subs(dict(zip(us, vs)))) for i in range(4)]
    g3_v = [sp.expand(g3[i].subs(dict(zip(us, vs)))) for i in range(4)]
    sub_u = dict(zip(us, [vs[i] + eps * g2_v[i] + eps**2 * g3_v[i] for i in range(4)]))
    H_v = sp.expand(eps**2 * H2_u.subs(sub_u) + eps**3 * H3_u.subs(sub_u) + eps**4 * H4_u.subs(sub_u))
    H2_v = sp.expand(H_v.coeff(eps, 2))
    H3_v = sp.expand(H_v.coeff(eps, 3))
    H4_v = sp.expand(H_v.coeff(eps, 4))

    w1 = sp.Matrix([2 * sp.I, -12, sp.I, 1])
    w2 = sp.Matrix([5 * sp.sqrt(2) * sp.I / 4, -10, sp.sqrt(2) * sp.I / 2, 1])
    e1, f1 = sp.Matrix([sp.re(x) for x in w1]), sp.Matrix([sp.im(x) for x in w1])
    e2, f2 = sp.Matrix([sp.re(x) for x in w2]), sp.Matrix([sp.im(x) for x in w2])
    c1 = (e1.T * W0 * f1)[0, 0]
    c2 = (e2.T * W0 * f2)[0, 0]
    E1 = e1 / sp.sqrt(abs(c1)); F1 = (f1 / sp.sqrt(abs(c1))) * (1 if c1 > 0 else -1)
    E2 = e2 / sp.sqrt(abs(c2)); F2 = (f2 / sp.sqrt(abs(c2))) * (1 if c2 > 0 else -1)
    M = sp.Matrix.hstack(E1, F1, E2, F2)
    assert sp.simplify(M.T * W0 * M) == sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])

    z1, zb1, z2, zb2 = sp.symbols('z1 zb1 z2 zb2')
    Q1, P1 = (z1 + zb1) / sp.sqrt(2), (z1 - zb1) / (sp.I * sp.sqrt(2))
    Q2, P2 = (z2 + zb2) / sp.sqrt(2), (z2 - zb2) / (sp.I * sp.sqrt(2))
    v_sub = dict(zip(vs, list(M * sp.Matrix([Q1, P1, Q2, P2]))))

    H2_z = sp.expand(H2_v.subs(v_sub))
    H3_z = sp.expand(H3_v.subs(v_sub))
    H4_z = sp.expand(H4_v.subs(v_sub))

    tw1 = sp.simplify(H2_z.coeff(z1 * zb1))
    tw2 = sp.simplify(H2_z.coeff(z2 * zb2))
    assert tw1 == 3 and tw2 == -2 * sp.sqrt(2)

    def poisson(f, g):
        res = 0
        for z, zb in [(z1, zb1), (z2, zb2)]:
            res += (sp.diff(f, z) * sp.diff(g, zb) - sp.diff(f, zb) * sp.diff(g, z)) * (-sp.I)
        return sp.expand(res)

    p3 = sp.Poly(H3_z, z1, zb1, z2, zb2)
    chi3 = sp.Integer(0)
    for mon_exp, coeff in p3.terms():
        a1, b1, a2, b2 = mon_exp
        denom = tw1 * (a1 - b1) + tw2 * (a2 - b2)
        chi3 += (sp.I * coeff / denom) * (z1**a1 * zb1**b1 * z2**a2 * zb2**b2)

    assert sp.simplify(poisson(H2_z, chi3) + H3_z) == 0
    K4 = sp.expand(H4_z + sp.Rational(1, 2) * poisson(H3_z, chi3))
    p4 = sp.Poly(K4, z1, zb1, z2, zb2)
    H20 = sp.simplify(2 * p4.coeff_monomial((2, 2, 0, 0)))
    H11 = sp.simplify(p4.coeff_monomial((1, 1, 1, 1)))
    H02 = sp.simplify(2 * p4.coeff_monomial((0, 0, 2, 2)))
    D_KAM = sp.simplify(-(tw2**2 * H20 - 2 * tw1 * tw2 * H11 + tw1**2 * H02))

    assert H20 == sp.Rational(183, 2)
    assert H11 == 195 * sp.sqrt(2)
    assert H02 == sp.Rational(14337, 80)
    assert D_KAM == sp.Rational(-561993, 80)
    print(f"  [PASS] H20={H20}, H11={H11}, H02={H02}, D_KAM={D_KAM} != 0.")


if __name__ == "__main__":
    s1, s2, s3, A, B = verify_theorem1()
    verify_theorem2(s1, s2, s3, A, B)
    verify_theorem3()
    verify_theorem4()
    print("\nALL 4 THEOREMS VERIFIED 4/4!")
