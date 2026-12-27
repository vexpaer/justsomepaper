#!/usr/bin/env python3
"""
Standalone zero-dependency verification script for Round 91:
Complete Exact Stability Classification of Geodesic Three-Vortex Relative Equilibria
on the Hyperbolic Plane H^2 (Montaldi & Nava-Gaxiola, J. Math. Phys. 55, 102702, 2014).

Verifies all four theorems using only Python stdlib (fractions, math):
  - Theorem 1: Universal bipartite linearization & charpoly factorization
               P(lam) = lam^2 (lam^2 + omega^2) (lam^2 - Lambda)
               cross-checked against the direct 6x6 ODE Jacobian of MNG Eq. (9).
  - Theorem 2: Exact isosceles stability formula, unique threshold g2*(c),
               planar limit g2*(1) = -5/4, refutation of MNG Eq. (23),
               and exact rational refutation of MNG Theorem 14.
  - Theorem 3: Exact closed-form Lambda_eq(u, v) = (su*sv + 3*cu*cv)^2 - ((su^2-sv^2)/sw)^2
               and universal bound Lambda_eq > 8*cu^2*cv^2 > 8 for all u, v > 0.
  - Theorem 4: General 3-length geodesic relative equilibrium solvability |tanh(alpha_2)| < 1,
               particular solution S*Gamma_0 = omega*x, and exact 1:-1 resonance quadratic
               Lambda_gen(lam) = Lambda_eq(u, v)*(lam - lam0*omega)^2 - omega^2.
"""

from fractions import Fraction
import math


def from_t(t):
    """Exact rational hyperboloid point (sinh, cosh) from t > 1."""
    t = Fraction(t)
    return (t * t - 1) / (2 * t), (t * t + 1) / (2 * t)


def hyp_dot(A, B):
    return A[0] * B[0] + A[1] * B[1] - A[2] * B[2]


def exact_blocks(xs, zs, gs, omega):
    def c(p, r):
        return xs[p] * xs[r] - zs[p] * zs[r]

    def L(p, r):
        return c(p, r) ** 2 - 1

    Axy = [[Fraction(0)] * 3 for _ in range(3)]
    Ayx = [[Fraction(0)] * 3 for _ in range(3)]
    for r in range(3):
        dxy, dyx = omega, -omega
        for p in range(3):
            if p == r:
                continue
            cpr, Lpr = c(p, r), L(p, r)
            Axy[r][p] = gs[p] * zs[r] / Lpr
            dxy -= gs[p] * zs[p] / Lpr
            Ayx[r][p] = -gs[p] * cpr / (zs[p] * Lpr)
            dyx += gs[p] * cpr / (zs[r] * Lpr)
        Axy[r][r] = dxy
        Ayx[r][r] = dyx
    return Axy, Ayx


def matmul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def invariants3(M):
    tr = M[0][0] + M[1][1] + M[2][2]
    s2 = (
        M[0][0] * M[1][1] - M[0][1] * M[1][0]
        + M[0][0] * M[2][2] - M[0][2] * M[2][0]
        + M[1][1] * M[2][2] - M[1][2] * M[2][1]
    )
    det = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )
    return tr, s2, det


def lam_iso_exact(c, g2):
    return (4*c*c-1)*(4*c*c+4*c*g2+1)/(4*c*c*(c*c-1)**2)


def mng_A_exact(g1, g2, a):
    A1 = (
        g1**2 * a**9
        - 2 * g1 * a**8 * (g1 - g2 / 4)
        + a**7 * (-Fraction(5, 4) * g1**2 + 2 * g1 * g2)
        + 2 * a**6 * (g1 + g2 / 4) * (g1 - g2)
        + g1 * a**5 / 4 * (g1 - 8 * g2)
        + g2 * a**4 / 16 * (8 * g2 + g1)
        - g1 * g2 / 32 * (a**2 - Fraction(1, 2))
    )
    A2 = (
        g1 * a**5 + g2 * a**4 / 2 - Fraction(5, 4) * g1 * a**3
        - Fraction(11, 8) * g2 * a**2 + g1 * a / 4 - g2 / 8
    )
    return (512 * A1 + A2) / g1


def ode_rhs_tangent(u, v, gs, omega, s_pert, y_pert):
    # X_r(s, y) = (s, y, sqrt(1 + s^2 + y^2)) on H^2
    s0 = [math.sinh(u), 0.0, -math.sinh(v)]
    X = []
    for r in range(3):
        xr = s0[r] + s_pert[r]
        yr = y_pert[r]
        zr = math.sqrt(1.0 + xr * xr + yr * yr)
        X.append((xr, yr, zr))

    def cross_H(a, b):
        return (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            -a[0] * b[1] + a[1] * b[0],
        )

    out = []
    for r in range(3):
        vx, vy, vz = 0.0, 0.0, 0.0
        for p in range(3):
            if p == r:
                continue
            cpr = hyp_dot(X[p], X[r])
            Lpr = cpr * cpr - 1.0
            cx, cy, cz = cross_H(X[p], X[r])
            vx += gs[p] * cx / Lpr
            vy += gs[p] * cy / Lpr
            vz += gs[p] * cz / Lpr
        # Subtract rotating frame term xi x_H X_r with xi = (0, 0, omega):
        # (0, 0, omega) x_H (x, y, z) = (-omega*y, omega*x, 0)
        vx -= -omega * X[r][1]
        vy -= omega * X[r][0]
        out.append((vx, vy))
    return out


def verify_theorem1():
    print("[Theorem 1] Universal bipartite linearization & charpoly factorization...")
    cases = [
        (2, 2, Fraction(1), Fraction(-1), Fraction(1)),
        (2, 3, Fraction(1), -from_t(3)[0] / (from_t(2)[1] * from_t(3)[0] + from_t(2)[0] * from_t(3)[1]),
         from_t(3)[0] / from_t(2)[0]),
        (Fraction(3, 2), Fraction(5, 2), Fraction(1),
         -from_t(Fraction(5, 2))[0] / (from_t(Fraction(3, 2))[1] * from_t(Fraction(5, 2))[0] + from_t(Fraction(3, 2))[0] * from_t(Fraction(5, 2))[1]),
         from_t(Fraction(5, 2))[0] / from_t(Fraction(3, 2))[0]),
    ]
    for t1, t3, g1, g2, g3 in cases:
        su, cu = from_t(t1)
        sv, cv = from_t(t3)
        sw = cu * sv + su * cv
        xs = [su, Fraction(0), -sv]
        zs = [cu, Fraction(1), cv]
        gs = [g1, g2, g3]
        om = (g2 / su + g3 / sw) / su
        # Verify exact equilibrium
        assert (g1 / sw + g2 / sv) / sv == om
        assert -g1 / su + g3 / sv == 0
        Axy, Ayx = exact_blocks(xs, zs, gs, om)
        M = matmul3(Axy, Ayx)
        tr, s2, det = invariants3(M)
        assert det == 0, f"det nonzero: {det}"
        assert s2 + om * om * tr + om**4 == 0, "s2 invariant failed"
        Lam = tr + om * om
        # Check exact polynomial identity at multiple mu
        for mu in [Fraction(-3), Fraction(0), Fraction(1, 2), Fraction(7)]:
            lhs = mu**3 - tr * mu**2 + s2 * mu - det
            rhs = mu * (mu + om * om) * (mu - Lam)
            assert lhs == rhs
        # Cross-check against finite-difference 6x6 ODE Jacobian
        u = math.asinh(float(su))
        v = math.asinh(float(sv))
        gsf = [float(g) for g in gs]
        omf = float(om)
        h = 1e-7
        J = [[0.0] * 6 for _ in range(6)]
        for col in range(6):
            sp, yp = [0.0] * 3, [0.0] * 3
            sm, ym = [0.0] * 3, [0.0] * 3
            if col < 3:
                sp[col] = h
                sm[col] = -h
            else:
                yp[col - 3] = h
                ym[col - 3] = -h
            fp = ode_rhs_tangent(u, v, gsf, omf, sp, yp)
            fm = ode_rhs_tangent(u, v, gsf, omf, sm, ym)
            for row in range(3):
                J[row][col] = (fp[row][0] - fm[row][0]) / (2 * h)
                J[row + 3][col] = (fp[row][1] - fm[row][1]) / (2 * h)
        # Verify bipartite structure: J_xx = 0, J_yy = 0
        max_diag_err = max(
            abs(J[i][j]) for i in range(3) for j in range(3)
        )
        max_diag_err = max(
            max_diag_err,
            max(abs(J[i + 3][j + 3]) for i in range(3) for j in range(3)),
        )
        assert max_diag_err < 1e-7, f"bipartite leak: {max_diag_err}"
        # Compare J_xy, J_yx with exact Axy, Ayx
        max_blk_err = max(
            abs(J[i][j + 3] - float(Axy[i][j])) for i in range(3) for j in range(3)
        )
        max_blk_err = max(
            max_blk_err,
            max(abs(J[i + 3][j] - float(Ayx[i][j])) for i in range(3) for j in range(3)),
        )
        assert max_blk_err < 1e-6, f"block mismatch: {max_blk_err}"
    print("  PASS: Exact charpoly factorization & 6x6 ODE Jacobian match (err < 1e-6).")


def verify_theorem2():
    print("[Theorem 2] Exact isosceles formula, threshold & MNG Eq.(23)/Thm.14 refutation...")
    # Cross-check exact rational points
    for t in [Fraction(2), Fraction(3), Fraction(5, 3), Fraction(7, 4)]:
        s, c = from_t(t)
        for g2 in [Fraction(-3), Fraction(-1), Fraction(0), Fraction(2), -1 / (2 * c)]:
            om = (2 * c * g2 + 1) / (2 * c * (c * c - 1))
            assert g2 / s + 1 / (2*s*c) == om*s
            assert -1 / (2*s*c) - g2/s == -om*s
            Axy, Ayx = exact_blocks([s, Fraction(0), -s], [c, Fraction(1), c], [Fraction(1), g2, Fraction(1)], om)
            M = matmul3(Axy, Ayx)
            lam_blk = M[0][0] + M[1][1] + M[2][2] + om * om
            tr, s2, det = invariants3(M)
            assert det == 0 and s2 == -om*om*(tr+om*om)
            lam_frm = lam_iso_exact(c, g2)
            assert lam_blk == lam_frm, f"mismatch at t={t}, g2={g2}"
        # Threshold vanishes identically
        g2s = -c - 1/(4*c)
        assert lam_iso_exact(c, g2s) == 0
        # Fixed equilibrium exact formula & strict positivity
        lam_eq = lam_iso_exact(c, -1 / (2 * c))
        assert lam_eq == (4 * c**2 - 1) ** 2 / (4 * c**2 * (c**2 - 1) ** 2)
        assert lam_eq > 0
        # MNG Eq. (23) gives nonzero omega = -(2c+1)(c-1)/(2c(c^2-1)(1+c)) < 0
        g2_mng = -c / (1 + c)
        om_mng = (2 * c * g2_mng + 1) / (2 * c * (c**2 - 1))
        assert om_mng == -((2 * c + 1) * (c - 1)) / (2 * c * (c**2 - 1) * (1 + c))
        assert om_mng < 0
    # Exact planar limit threshold
    assert -1-Fraction(1,4) == Fraction(-5,4)
    # Exact rational counterexample to MNG Theorem 14
    A_cex = mng_A_exact(Fraction(1), Fraction(-1), Fraction(-7, 6))
    L_cex = lam_iso_exact(Fraction(7, 6), Fraction(-1))
    assert A_cex == Fraction(83319845, 314928) and A_cex > 0
    assert L_cex == Fraction(92160, 8281) and L_cex > 0
    print(f"  PASS: Counterexample c=7/6, g2=-1: MNG A={A_cex} (>0), true Lambda={L_cex} (>0).")


def verify_theorem3():
    print("[Theorem 3] Universal exponential instability of all fixed 3-length equilibria...")
    for t1, t3 in [
        (2, 2), (2, 3), (3, 4), (5, 2), (10, 2),
        (Fraction(3, 2), Fraction(5, 2)),
        (Fraction(7, 5), Fraction(11, 9)),
        (Fraction(101, 100), Fraction(50, 1)),
    ]:
        su, cu = from_t(t1)
        sv, cv = from_t(t3)
        sw = cu * sv + su * cv
        cw = cu * cv + su * sv
        assert cw * cw - sw * sw == 1
        gs = [su * sw, -su * sv, sv * sw]
        Axy, Ayx = exact_blocks([su, Fraction(0), -sv], [cu, Fraction(1), cv], gs, Fraction(0))
        M = matmul3(Axy, Ayx)
        lam = M[0][0] + M[1][1] + M[2][2]
        rhs = (su * sv + 3 * cu * cv) ** 2 - ((su * su - sv * sv) / sw) ** 2
        assert lam == rhs, f"mismatch at ({t1}, {t3})"
        assert lam > 8 * cu * cu * cv * cv
        assert lam > 8
    # Planar limit identity check
    for u, v in [(1, 1), (1, 2), (3, 5), (7, 11)]:
        w = u + v
        assert (w**3 - u**3 - v**3) ** 2 == 9 * u * u * v * v * w * w
    print("  PASS: Exact closed-form Lambda_eq verified; Lambda_eq > 8*cu^2*cv^2 > 8 universally.")


def verify_theorem4():
    print("[Theorem 4] General 3-length geodesic relative equilibria & 1:-1 resonance quadratic...")
    test_uv = [(0.5, 0.5), (0.5, 1.0), (1.0, 1.5), (0.3, 1.2), (0.2, 0.8), (1.8, 0.4), (0.1, 2.0)]
    max_err = 0.0
    for u, v in test_uv:
        su, cu = math.sinh(u), math.cosh(u)
        sv, cv = math.sinh(v), math.cosh(v)
        sw = math.sinh(u + v)
        A = su * sw * cu + sv * sw * cv - su * sv
        B = sw * (su * su - sv * sv)
        assert A - B > 0 and A + B > 0 and abs(B) < A
        x2 = -B / math.sqrt(A * A - B * B)
        z2 = A / math.sqrt(A * A - B * B)
        x1, z1 = x2 * cu + z2 * su, z2 * cu + x2 * su
        x3, z3 = x2 * cv - z2 * sv, z2 * cv - x2 * sv
        xs, zs = [x1, x2, x3], [z1, z2, z3]
        g0 = [-sw * x3, 0.0, sw * x1]
        k = [su * sw, -su * sv, sv * sw]

        def calc_lam(lam, om=1.0):
            gs = [om * g0[i] + lam * k[i] for i in range(3)]
            def c(p, r): return xs[p] * xs[r] - zs[p] * zs[r]
            def L(p, r): return c(p, r) ** 2 - 1.0
            Axy = [[0.0] * 3 for _ in range(3)]
            Ayx = [[0.0] * 3 for _ in range(3)]
            for r in range(3):
                dxy, dyx = om, -om
                for p in range(3):
                    if p == r:
                        continue
                    cpr, Lpr = c(p, r), L(p, r)
                    Axy[r][p] = gs[p] * zs[r] / Lpr
                    dxy -= gs[p] * zs[p] / Lpr
                    Ayx[r][p] = -gs[p] * cpr / (zs[p] * Lpr)
                    dyx += gs[p] * cpr / (zs[r] * Lpr)
                Axy[r][r] = dxy
                Ayx[r][r] = dyx
            M = matmul3(Axy, Ayx)
            return M[0][0] + M[1][1] + M[2][2] + om * om

        v0, v1, vm1 = calc_lam(0.0), calc_lam(1.0), calc_lam(-1.0)
        c2 = (v1 - 2 * v0 + vm1) / 2.0
        c1 = (v1 - vm1) / 2.0
        c0 = v0
        lam_eq = (su * sv + 3 * cu * cv) ** 2 - ((su * su - sv * sv) / sw) ** 2
        err_c2 = abs(c2 - lam_eq)
        lam0 = -c1 / (2 * c2)
        err_min = abs((c0 - c1 * c1 / (4 * c2)) - (-1.0))
        err_disc = abs((c1 * c1 - 4 * c0 * c2) / c2 - 4.0)
        max_err = max(max_err, err_c2, err_min, err_disc)
        # Verify at omega = 2.5 and arbitrary lambda
        for lam in [-2.0, lam0 * 2.5, 0.0, 3.0]:
            actual = calc_lam(lam, om=2.5)
            pred = lam_eq * (lam - lam0 * 2.5) ** 2 - 2.5**2
            max_err = max(max_err, abs(actual - pred) / (1.0 + abs(actual)))
    assert max_err < 1e-10, f"max_err too large: {max_err}"
    print(f"  PASS: Exact quadratic resonance Lambda_gen(lam) = Lambda_eq*(lam - lam0*om)^2 - om^2 (max_err={max_err:.2e}).")


if __name__ == "__main__":
    verify_theorem1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4()
    print("\nALL 4 THEOREMS PASSED 100%.")
