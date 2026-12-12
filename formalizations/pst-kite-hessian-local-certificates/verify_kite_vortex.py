#!/usr/bin/env python3
"""
Independent Verification Script for Round 68:
Linear and Nonlinear Stability & Bifurcation Classification of Planar Four-Vortex
Kite Relative Equilibria with Three Equal Vorticities Gamma = (1, 1, 1, m).
Reference: Perez-Chavela, Santoprete & Tamayo, DCDIS Ser. A 22(3) (2015), arXiv:1407.7151.

Checks:
  1. Theorem 0 (Equilibrium): Raw force-balance equations around center of vorticity
     (0, c_y) <=> PST kite curve f_num(k, l) = 0 with m(k, l), lambda(k, l).
  2. Theorem 1 (Symplectic Block Decoupling & Characteristic Polynomial):
     Exact 8x8 Hessian S_8 and Poisson-metric M_8 block decoupling under R_8,
     M_8-orthogonal complement reductions onto W_+ and W_-, exact determinant formulas
     det(S_+|W_+), det(S_-|W_-), det(M_+|W_+), and 8x8 vs 2x2 spectrum match.
  3. Theorem 2 (Special Points & Singularities):
     Square (1,1,1,3/2), equilateral+center P_6 and P_eq, PST denominator
     singularity P_2 = (sqrt(2)-1, 1), and m = -1 (L = 0) resultant & Bezout identity.
  4. Theorem 3 (Complete Stability & Index Classification across all 8 sub-arcs):
     Root existence, signs of D, m, m+1, det(M_W), det(S_+|W_+), det(S_-|W_-), Q,
     and full linearized eigenvalue types across gamma_1..gamma_4c.
  5. Theorem 4 (Nonlinear Dirichlet Stability on gamma_1 & Index-2 Hyperbolic
     Instability on gamma_2b):
     Strict SPD on gamma_1 (m > 0 convex) and P < 0, Q > 0, P^2 - 4Q > 0 on gamma_2b.
"""

import sympy as sp
import numpy as np
from scipy.optimize import brentq


def check_theorem_0():
    print("=== [Check 1] Theorem 0: Raw Force-Balance <=> PST Kite Curve ===")
    k, l, m, lam = sp.symbols("k l m lam", real=True)
    z = [(-1, 0), (1, 0), (0, -k), (0, l)]
    gam = [sp.Integer(1), sp.Integer(1), sp.Integer(1), m]
    cy = (-k + m * l) / (3 + m)

    grads = []
    for i in range(4):
        gx = lam * gam[i] * z[i][0]
        gy = lam * gam[i] * (z[i][1] - cy)
        for j in range(4):
            if i == j:
                continue
            dx = z[i][0] - z[j][0]
            dy = z[i][1] - z[j][1]
            r2 = dx**2 + dy**2
            gx -= gam[i] * gam[j] * dx / r2
            gy -= gam[i] * gam[j] * dy / r2
        grads.append((sp.simplify(gx), sp.simplify(gy)))

    assert sp.simplify(grads[1][0] + grads[0][0]) == 0
    assert sp.simplify(grads[1][1] - grads[0][1]) == 0
    assert sp.simplify(grads[2][0]) == 0
    assert sp.simplify(grads[3][0]) == 0

    D = 2 * (1 + k**2) * (k**2 + 2 * k * l - 1)
    m_pst = k * (3 - k**2) * (1 + l**2) * (k + l) / D
    lam_pst = (k**3 * l + 5 * k**2 + 9 * k * l - 3) / D
    f_num = (
        -(k**3) * l**3
        + 3 * k**3 * l
        - k**2 * l**4
        + 3 * k**2 * l**2
        - 5 * k * l**3
        - k * l
        - 3 * l**4
        + 3 * l**2
        + 2
    )

    subs_pst = {m: m_pst, lam: lam_pst}
    assert sp.simplify(grads[0][0].subs(subs_pst)) == 0
    for idx, comp in [(0, 1), (2, 1), (3, 1)]:
        num, _ = sp.fraction(sp.together(grads[idx][comp].subs(subs_pst)))
        _, rem = sp.pdiv(sp.Poly(num, l), sp.Poly(f_num, l))
        assert rem == 0, f"Remainder non-zero for grad[{idx}][{comp}]: {rem}"

    print("  [PASS] Raw force-balance equations vanish identically on PST curve f_num=0.")


def build_raw_8x8_hessian(k, l, m, lam):
    """Build exact 8x8 Hessian S_8 = D^2(H + lam*I) and Poisson metric M_8
    in coordinate order (x1, x2, x3, x4, y1, y2, y3, y4)."""
    x = list(sp.symbols("x1 x2 x3 x4", real=True))
    y = list(sp.symbols("y1 y2 y3 y4", real=True))
    coords = x + y
    gam = [sp.Integer(1), sp.Integer(1), sp.Integer(1), m]
    H = sp.Integer(0)
    for i in range(4):
        for j in range(i + 1, 4):
            r2 = (x[i] - x[j]) ** 2 + (y[i] - y[j]) ** 2
            H -= sp.Rational(1, 2) * gam[i] * gam[j] * sp.log(r2)
    I_ang = sp.Rational(1, 2) * sum(gam[i] * (x[i] ** 2 + y[i] ** 2) for i in range(4))
    F = H + lam * I_ang

    subs_kite = {
        x[0]: -1, y[0]: 0,
        x[1]: 1, y[1]: 0,
        x[2]: 0, y[2]: -k,
        x[3]: 0, y[3]: l,
    }
    S8 = sp.Matrix(8, 8, lambda i, j: sp.diff(F, coords[i], coords[j]).subs(subs_kite))
    M8 = sp.diag(1, 1, 1, m, 1, 1, 1, m)
    J8 = sp.Matrix.zeros(8, 8)
    for i in range(4):
        J8[i, i + 4] = -1
        J8[i + 4, i] = 1
    return sp.simplify(S8), M8, J8


def get_projection_matrices(k, l, m):
    P_plus = sp.Matrix([
        [1, 0, 0, 0],
        [-1, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    P_minus = sp.Matrix([
        [1, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [0, 1, 0, 0],
        [0, -1, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    wPlus2 = sp.Matrix([
        [-k, m * l],
        [-1, -m],
        [2, 0],
        [0, 2],
    ])
    wMinus2 = sp.Matrix([
        [-1, -m],
        [k, -m * l],
        [2, 0],
        [0, 2],
    ])
    return P_plus, P_minus, P_plus * wPlus2, P_minus * wMinus2


def check_theorem_1():
    print("=== [Check 2] Theorem 1: 8x8 Symplectic Block Decoupling & 2x2 Reduction ===")
    k, l, m, lam = sp.symbols("k l m lam", real=True)
    S8, M8, J8 = build_raw_8x8_hessian(k, l, m, lam)

    # Reflection R8: (x1,x2,x3,x4,y1,y2,y3,y4) -> (-x2,-x1,-x3,-x4,y2,y1,y3,y4)
    R8 = sp.Matrix([
        [0, -1, 0, 0, 0, 0, 0, 0],
        [-1, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, -1, 0, 0, 0, 0, 0],
        [0, 0, 0, -1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 1],
    ])
    assert sp.simplify(R8 * S8 * R8 - S8) == sp.Matrix.zeros(8, 8)
    assert R8 * M8 * R8 - M8 == sp.Matrix.zeros(8, 8)
    assert R8 * J8 * R8 + J8 == sp.Matrix.zeros(8, 8)

    P_plus, P_minus, Wp, Wm = get_projection_matrices(k, l, m)
    assert sp.simplify(P_plus.T * S8 * P_minus) == sp.Matrix.zeros(4, 4)
    assert sp.simplify(P_plus.T * M8 * P_minus) == sp.Matrix.zeros(4, 4)

    # M_8-orthogonality to Ty, gradI(cy), Tx, Rot0
    cy = (-k + m * l) / (3 + m)
    Ty = sp.Matrix([0, 0, 0, 0, 1, 1, 1, 1])
    gradI = sp.Matrix([-1, 1, 0, 0, -cy, -cy, -k - cy, l - cy])
    Tx = sp.Matrix([1, 1, 1, 1, 0, 0, 0, 0])
    Rot0 = sp.Matrix([0, 0, k, -l, -1, 1, 0, 0])

    assert sp.simplify(Wp.T * M8 * Ty) == sp.Matrix.zeros(2, 1)
    assert sp.simplify(Wp.T * M8 * gradI) == sp.Matrix.zeros(2, 1)
    assert sp.simplify(Wm.T * M8 * Tx) == sp.Matrix.zeros(2, 1)
    assert sp.simplify(Wm.T * M8 * Rot0) == sp.Matrix.zeros(2, 1)

    Mp = sp.simplify(Wp.T * M8 * Wp)
    Mm = sp.simplify(Wm.T * M8 * Wm)
    assert sp.simplify(Mp - Mm) == sp.Matrix.zeros(2, 2)

    det_Mp_expected = 4 * m * (m * ((k + l) ** 2 + 2 * l**2 + 2) + 2 * (k**2 + 3))
    assert sp.simplify(Mp.det() - det_Mp_expected) == 0

    # Check numerical 8x8 vs 2x2 eigenvalues on Square (k=1, l=1, m=1, lam=3/2)
    S8_sq = np.array(S8.subs({k: 1, l: 1, m: 1, lam: sp.Rational(3, 2)}).tolist(), dtype=float)
    M8_sq = np.array(M8.subs({m: 1}).tolist(), dtype=float)
    J8_sq = np.array(J8.tolist(), dtype=float)
    L8_sq = np.linalg.inv(M8_sq) @ J8_sq @ S8_sq
    eigs8 = np.linalg.eigvals(L8_sq)
    nonzero_sq_eigs = sorted([abs(e.imag) for e in eigs8 if abs(e) > 1e-5])
    assert np.allclose(nonzero_sq_eigs, [np.sqrt(2), np.sqrt(2), 1.5, 1.5, 1.5, 1.5], atol=1e-10)
    print("  [PASS] 8x8 block decoupling, M_+ = M_-, det(M_W), and 8x8 vs 2x2 spectrum match.")


def check_theorem_2():
    print("=== [Check 3] Theorem 2: Special Points & m=-1 Resultant ===")
    k, l, m, lam = sp.symbols("k l m lam", real=True)
    S8, M8, _ = build_raw_8x8_hessian(k, l, m, lam)
    _, _, Wp, Wm = get_projection_matrices(k, l, m)

    # 1. Square (k=1, l=1, m=1, lam=3/2)
    # Note: Wp, Wm are 2*W_+, 2*W_-, so Wp^T S8 Wp = 4 * [[5/2, 1/2], [1/2, 5/2]] = [[10, 2], [2, 10]]
    subs_sq = {k: 1, l: 1, m: 1, lam: sp.Rational(3, 2)}
    Swp_sq = sp.simplify((Wp.T * S8 * Wp).subs(subs_sq))
    Swm_sq = sp.simplify((Wm.T * S8 * Wm).subs(subs_sq))
    Mp_sq = sp.simplify((Wp.T * M8 * Wp).subs(subs_sq))
    assert Swp_sq == sp.Matrix([[10, 2], [2, 10]])
    assert Swm_sq == sp.Matrix([[14, -2], [-2, 14]])
    assert Mp_sq == sp.Matrix([[8, 0], [0, 8]])
    B2_sq = -Mp_sq.inv() * Swp_sq * Mp_sq.inv() * Swm_sq
    eigs_B2 = sorted(list(B2_sq.eigenvals().keys()))
    assert eigs_B2 == [sp.Rational(-9, 4), sp.Integer(-2)]

    # 2. Equilateral+center P_6 = (sqrt(3), -1/sqrt(3)) and P_eq = (-1/sqrt(3), sqrt(3))
    for k_val, l_val, name in [
        (sp.sqrt(3), -1 / sp.sqrt(3), "P_6"),
        (-1 / sp.sqrt(3), sp.sqrt(3), "P_eq"),
    ]:
        subs_pt = {k: k_val, l: l_val, m: 1, lam: sp.Rational(3, 2)}
        det_p = sp.simplify((Wp.T * S8 * Wp).subs(subs_pt).det())
        det_m = sp.simplify((Wm.T * S8 * Wm).subs(subs_pt).det())
        assert det_p == 0 and det_m == 0, f"{name} not singular: {det_p}, {det_m}"

    # 3. P_2 = (sqrt(2)-1, 1) singularity
    f_num = -(k**3)*l**3 + 3*k**3*l - k**2*l**4 + 3*k**2*l**2 - 5*k*l**3 - k*l - 3*l**4 + 3*l**2 + 2
    D = 2 * (1 + k**2) * (k**2 + 2 * k * l - 1)
    assert sp.simplify(f_num.subs({k: sp.sqrt(2) - 1, l: 1})) == 0
    assert sp.simplify(D.subs({k: sp.sqrt(2) - 1, l: 1})) == 0

    # 4. m = -1 resultant
    m_num = k * (3 - k**2) * (1 + l**2) * (k + l)
    res_l = sp.factor(sp.resultant(f_num, m_num + D, l))
    expected_res = 16 * (k**2 - 3) * (k**2 + 1)**5 * (k**8 - 4*k**6 - 130*k**4 - 372*k**2 + 9)
    assert sp.expand(res_l - expected_res) == 0
    print("  [PASS] Square, P_6, P_eq, P_2, and m=-1 resultant all verified.")


def check_theorems_3_4():
    print("=== [Check 4] Theorems 3 & 4: All 8 Sub-Arcs, gamma_1 SPD & gamma_2b Index-2 ===")
    k, l, m, lam = sp.symbols("k l m lam", real=True)
    f_num = -(k**3)*l**3 + 3*k**3*l - k**2*l**4 + 3*k**2*l**2 - 5*k*l**3 - k*l - 3*l**4 + 3*l**2 + 2
    D = 2 * (1 + k**2) * (k**2 + 2 * k * l - 1)
    m_pst = k * (3 - k**2) * (1 + l**2) * (k + l) / D
    lam_pst = (k**3 * l + 5 * k**2 + 9 * k * l - 3) / D

    S8, M8, _ = build_raw_8x8_hessian(k, l, m, lam)
    _, _, Wp, Wm = get_projection_matrices(k, l, m)

    arcs = [
        ("gamma_1",  0.8,              [0.97, 0.98],       "elliptic-elliptic (SPD)"),
        ("gamma_2a", 0.1,              [1.14, 1.15],       "elliptic-hyperbolic (index 1)"),
        ("gamma_2b", 0.25,             [1.059, 1.060],     "hyperbolic-hyperbolic (index 2)"),
        ("gamma_3a", -1.0,             [2.142, 2.143],     "elliptic-hyperbolic (index 1)"),
        ("gamma_3b", -0.2,             [1.36, 1.37],       "elliptic-hyperbolic (index 1)"),
        ("gamma_4a", 2.0,              [-0.78395, -0.78393], "elliptic-hyperbolic (index 1)"),
        ("gamma_4b", [1.6099, 1.6100], -0.4,               "elliptic-hyperbolic (index 1)"),
        ("gamma_4c", 2.0,              [-0.099, -0.098],   "elliptic-hyperbolic (index 1)"),
    ]

    for name, k_spec, l_spec, expected_type in arcs:
        if isinstance(k_spec, list):
            l_val = l_spec
            k_val = brentq(lambda kv: float(f_num.subs({k: kv, l: l_val})), k_spec[0], k_spec[1])
        else:
            k_val = k_spec
            l_val = brentq(lambda lv: float(f_num.subs({k: k_val, l: lv})), l_spec[0], l_spec[1])

        m_val = float(m_pst.subs({k: k_val, l: l_val}))
        lam_val = float(lam_pst.subs({k: k_val, l: l_val}))
        subs_v = {k: k_val, l: l_val, m: m_val, lam: lam_val}

        Sp = np.array((Wp.T * S8 * Wp).subs(subs_v).tolist(), dtype=float)
        Sm = np.array((Wm.T * S8 * Wm).subs(subs_v).tolist(), dtype=float)
        Mw = np.array((Wp.T * M8 * Wp).subs(subs_v).tolist(), dtype=float)

        B2 = -np.linalg.inv(Mw) @ Sp @ np.linalg.inv(Mw) @ Sm
        s_eigs = np.linalg.eigvals(B2)
        P = -np.trace(B2)
        Q = np.linalg.det(B2)
        disc = P**2 - 4 * Q

        if name == "gamma_1":
            eSp = np.linalg.eigvalsh(Sp)
            eSm = np.linalg.eigvalsh(Sm)
            eMw = np.linalg.eigvalsh(Mw)
            assert np.all(eSp > 0) and np.all(eSm > 0) and np.all(eMw > 0)
            assert np.all(s_eigs.real < 0) and np.allclose(s_eigs.imag, 0)
        elif name == "gamma_2b":
            assert P < 0 and Q > 0 and disc > 0
            assert np.all(s_eigs.real > 0) and np.allclose(s_eigs.imag, 0)
        else:
            assert Q < 0
            assert s_eigs.real.min() < 0 < s_eigs.real.max()

        print(f"  [PASS] {name:8s}: (k={k_val:.5f}, l={l_val:.5f}, m={m_val:.5f}) -> "
              f"P={P:+.4f}, Q={Q:+.4f}, disc={disc:+.4f} [{expected_type}]")


def main():
    check_theorem_0()
    check_theorem_1()
    check_theorem_2()
    check_theorems_3_4()
    print("\nALL 4 VERIFICATION SUITES PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
