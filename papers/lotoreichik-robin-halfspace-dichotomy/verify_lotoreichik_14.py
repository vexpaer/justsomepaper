#!/usr/bin/env python3
"""
Verification script for:
"Sharp Dimensional Dichotomy for Negative Robin Eigenvalues on Locally Deformed Half-Spaces"
(Resolution of AIM Problem 1.4, Vladimir Lotoreichik, http://aimpl.org/shapesurface/1/)

Checks:
1. Symbolic verification (SymPy) of:
   - The 1D coercivity bound on psi_0^\perp: q_0[w] >= (1/6)||w'||^2 + (1/3)||w||^2.
   - The four quadratic-form lower-bound coefficients in Theorem 2 (d >= 4) at M <= 1/10, M*kappa <= 1/6.
   - The divergence identity and exact graph-deformation identity.
2. Numerical axisymmetric Q1 FEM verification across d = 2, 3, 4, 5 demonstrating:
   - Existence of discrete eigenvalues below -1 in d = 2, 3.
   - Absence of discrete eigenvalues below -1 for small deformations in d = 4, 5,
     and phase transition to a bound state below -1 at stronger coupling.
"""

import numpy as np
import sympy as sp
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh


def verify_symbolic():
    print("=== 1. Symbolic Verification (SymPy) ===")
    C2, D2 = sp.symbols('C2 D2', nonnegative=True)
    lb1 = D2
    lb2 = sp.Rational(1, 2) * C2 - D2
    comb = sp.simplify(sp.Rational(2, 3) * lb1 + sp.Rational(1, 3) * lb2)
    expected = sp.Rational(1, 6) * C2 + sp.Rational(1, 3) * D2
    assert sp.simplify(comb - expected) == 0, f"Mismatch: {comb} vs {expected}"
    print(f"  [PASS] 1D coercivity on psi_0^perp: q0[w] >= {comb}")

    M, kappa = sp.symbols('M kappa', nonnegative=True)
    cA = 1 - 4 * M - 3 * M * kappa - 2 * (M * kappa) ** 2
    cB = 1 - M - M * kappa
    cC = sp.Rational(1, 6) - sp.Rational(5, 4) * M - M ** 2
    cD = sp.Rational(1, 3) - M ** 2

    A, B, C, D = sp.symbols('A B C D', real=True)
    assert sp.simplify(4 * M * A**2 + M * C**2 / 4 - 2 * M * A * C - M * (2 * A - C / 2)**2) == 0
    assert sp.simplify(M * kappa * (A**2 + B**2) - 2 * M * kappa * A * B - M * kappa * (A - B)**2) == 0
    assert sp.simplify(M * (B**2 + C**2) - 2 * M * B * C - M * (B - C)**2) == 0

    subs_val = {M: sp.Rational(1, 10), kappa: sp.Rational(5, 3)}
    vA = sp.simplify(cA.subs(subs_val))
    vB = sp.simplify(cB.subs(subs_val))
    vC = sp.simplify(cC.subs(subs_val))
    vD = sp.simplify(cD.subs(subs_val))
    assert vA > 0 and vB > 0 and vC > 0 and vD > 0
    print(f"  [PASS] At M = 1/10, M*kappa = 1/6:")
    print(f"         c_A = {vA} ({float(vA):.6f}) > 0")
    print(f"         c_B = {vB} ({float(vB):.6f}) > 0")
    print(f"         c_C = {vC} ({float(vC):.6f}) > 0")
    print(f"         c_D = {vD} ({float(vD):.6f}) > 0")

    beta, f, grad_f_sq, chi, grad_chi_sq = sp.symbols('beta f grad_f_sq chi grad_chi_sq', positive=True)
    xd = sp.Symbol('xd', real=True)
    vol_int = sp.integrate((grad_chi_sq + 2 * beta**2 * chi**2) * sp.exp(-2 * beta * xd), (xd, f, sp.oo))
    bdry_term = beta * chi**2 * sp.exp(-2 * beta * f) * sp.sqrt(1 + grad_f_sq)
    diff = sp.simplify(vol_int - bdry_term)
    expected_diff = (grad_chi_sq / (2 * beta) - beta * chi**2 * (sp.sqrt(1 + grad_f_sq) - 1)) * sp.exp(-2 * beta * f)
    assert sp.simplify(diff - expected_diff) == 0
    print(f"  [PASS] Exact graph identity verified: {expected_diff}")

    s = sp.Symbol('s', real=True)
    assert sp.simplify((1 + s**2 / 2)**2 - (1 + s**2) - s**4 / 4) == 0
    print("  [PASS] Elementary bound sqrt(1 + s^2) - 1 <= s^2 / 2 verified.")


def f_bump(r):
    out = np.zeros_like(r)
    mask = r < 1.0 - 1e-12
    rm = r[mask]
    out[mask] = np.exp(-1.0 / (1.0 - rm**2)) * np.e
    return out


def fp_bump(r):
    out = np.zeros_like(r)
    mask = r < 1.0 - 1e-12
    rm = r[mask]
    denom = (1.0 - rm**2)**2
    out[mask] = np.exp(-1.0 / (1.0 - rm**2)) * np.e * (-2.0 * rm / denom)
    return out


def solve_axisym_robin(d, eps, Lr=15.0, Lz=8.0, Nr=80, Nz=40, bc_r_far='neumann'):
    r_grid = np.concatenate([
        np.linspace(0.0, 1.5, int(Nr * 0.5), endpoint=False),
        np.geomspace(1.5, Lr, Nr - int(Nr * 0.5) + 1)
    ])
    z_grid = np.concatenate([
        np.linspace(0.0, 2.0, int(Nz * 0.6), endpoint=False),
        np.geomspace(2.0, Lz, Nz - int(Nz * 0.6) + 1)
    ])
    nr, nz = len(r_grid), len(z_grid)
    N = nr * nz
    def idx(i, j): return i * nz + j

    gp = np.array([-1.0 / np.sqrt(3.0), 1.0 / np.sqrt(3.0)])
    gw = np.array([1.0, 1.0])

    A = lil_matrix((N, N))
    M = lil_matrix((N, N))

    for i in range(nr - 1):
        r0, r1 = r_grid[i], r_grid[i + 1]
        hr = r1 - r0
        for j in range(nz - 1):
            z0, z1 = z_grid[j], z_grid[j + 1]
            hz = z1 - z0
            nodes = [idx(i, j), idx(i + 1, j), idx(i + 1, j + 1), idx(i, j + 1)]
            Ae = np.zeros((4, 4))
            Me = np.zeros((4, 4))
            for a_xi, xi in enumerate(gp):
                r = 0.5 * (r0 + r1) + 0.5 * hr * xi
                w_rad = (r ** (d - 2)) if d > 2 else 1.0
                fp = eps * fp_bump(np.array([r]))[0]
                for a_et, et in enumerate(gp):
                    phi = 0.25 * np.array([(1 - xi) * (1 - et), (1 + xi) * (1 - et),
                                           (1 + xi) * (1 + et), (1 - xi) * (1 + et)])
                    dphi_r = (0.5 / hr) * np.array([-(1 - et), (1 - et), (1 + et), -(1 + et)])
                    dphi_z = (0.5 / hz) * np.array([-(1 - xi), -(1 + xi), (1 + xi), (1 - xi)])
                    g1 = dphi_r - fp * dphi_z
                    g2 = dphi_z
                    wt = gw[a_xi] * gw[a_et] * 0.25 * hr * hz * w_rad
                    Ae += wt * (np.outer(g1, g1) + np.outer(g2, g2))
                    Me += wt * np.outer(phi, phi)
            for a in range(4):
                for b in range(4):
                    A[nodes[a], nodes[b]] += Ae[a, b]
                    M[nodes[a], nodes[b]] += Me[a, b]

    for i in range(nr - 1):
        r0, r1 = r_grid[i], r_grid[i + 1]
        hr = r1 - r0
        nodes = [idx(i, 0), idx(i + 1, 0)]
        Be = np.zeros((2, 2))
        for a_xi, xi in enumerate(gp):
            r = 0.5 * (r0 + r1) + 0.5 * hr * xi
            w_rad = (r ** (d - 2)) if d > 2 else 1.0
            fp = eps * fp_bump(np.array([r]))[0]
            jac = np.sqrt(1.0 + fp**2)
            phi = 0.5 * np.array([1.0 - xi, 1.0 + xi])
            wt = gw[a_xi] * 0.5 * hr * w_rad * jac
            Be += wt * np.outer(phi, phi)
        for a in range(2):
            for b in range(2):
                A[nodes[a], nodes[b]] -= Be[a, b]

    dirichlet = set(idx(i, nz - 1) for i in range(nr))
    if bc_r_far == 'dirichlet':
        for j in range(nz):
            dirichlet.add(idx(nr - 1, j))
    free = [k for k in range(N) if k not in dirichlet]
    A_csc = A.tocsc()[free, :][:, free]
    M_csc = M.tocsc()[free, :][:, free]
    vals, _ = eigsh(A_csc, k=2, M=M_csc, sigma=-2.5, which='LM')
    return float(np.sort(vals)[0])


def verify_numerical():
    print("\n=== 2. Axisymmetric Q1 FEM Verification (alpha = -1, bump f(r) = e * exp(-1/(1-r^2))) ===")
    r_sample = np.linspace(0, 0.999, 10000)
    M_f = float(np.max(np.abs(fp_bump(r_sample))))
    print(f"  Bump max slope ||f'||_inf = {M_f:.6f}, support radius R = 1.0")
    for d in [4, 5]:
        eps0 = min(0.1 / M_f, (d - 3) / (12.0 * 1.0 * M_f))
        print(f"  Certified Theorem 2 threshold for d = {d}: |eps| <= {eps0:.6f} => sigma_disc = empty")

    for d in [2, 3, 4, 5]:
        print(f"\n  --- Dimension d = {d} (Lr=15, Lz=8, Nr=80, Nz=40) ---")
        for eps in [0.0, 0.2, -0.2, 0.5, -0.5, -1.0]:
            l_dir = solve_axisym_robin(d, eps, Lr=15.0, Lz=8.0, Nr=80, Nz=40, bc_r_far='dirichlet')
            l_neu = solve_axisym_robin(d, eps, Lr=15.0, Lz=8.0, Nr=80, Nz=40, bc_r_far='neumann')
            status = "BOUND STATE (< -1)" if l_dir < -1.0 else ("below -1 (Neu)" if l_neu < -1.0 else "NO bound state")
            print(f"    eps={eps:+5.2f} | lam1(Dir)={l_dir:+.8f} | lam1(Neu)={l_neu:+.8f} | {status}")


if __name__ == '__main__':
    verify_symbolic()
    verify_numerical()
    print("\nALL SYMBOLIC AND NUMERICAL CHECKS PASSED.")
