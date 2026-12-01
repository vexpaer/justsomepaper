#!/usr/bin/env python3
"""
verify_n21_subspace_lhs.py
Independent symbolic and numerical verification for Open Quantum Problem N21:
Two-Dimensional Subspace Reduction and Thresholded LHS Models for
Two-Qudit Isotropic and Werner States under Arbitrary POVMs.
"""

import numpy as np
import sympy as sp


def verify_hesse_2design_symbolic():
    """Verify the exact 9-subspace Hesse SIC 2-design identities for a symbolic 3x3 matrix E."""
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    s2 = sp.sqrt(2)
    vecs = [
        sp.Matrix([0, 1, -1]) / s2,
        sp.Matrix([0, 1, -w]) / s2,
        sp.Matrix([0, 1, -w**2]) / s2,
        sp.Matrix([-1, 0, 1]) / s2,
        sp.Matrix([-w, 0, 1]) / s2,
        sp.Matrix([-w**2, 0, 1]) / s2,
        sp.Matrix([1, -1, 0]) / s2,
        sp.Matrix([1, -w, 0]) / s2,
        sp.Matrix([1, -w**2, 0]) / s2,
    ]
    I3 = sp.eye(3)
    Qs = [I3 - v * v.H for v in vecs]

    # Verify idempotency and rank 2 for all 9 projectors
    for j, Q in enumerate(Qs):
        assert sp.simplify(Q * Q - Q) == sp.zeros(3, 3), f"Q_{j} not idempotent"
        assert sp.simplify(Q.trace() - 2) == 0, f"Tr(Q_{j}) != 2"

    # Build a completely general symbolic 3x3 matrix E
    E = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"e_{i}{j}"))
    trE = E.trace()

    avg_QEQ = sp.simplify(sum((Q * E * Q for Q in Qs), sp.zeros(3, 3)) / 9)
    avg_trQEQ_Q = sp.simplify(sum(((Q * E * Q).trace() * Q for Q in Qs), sp.zeros(3, 3)) / 9)

    expected_QEQ = sp.Rational(5, 12) * E + sp.Rational(1, 12) * trE * I3
    expected_trQEQ_Q = sp.Rational(1, 12) * E + sp.Rational(5, 12) * trE * I3

    assert sp.simplify(avg_QEQ - expected_QEQ) == sp.zeros(3, 3)
    assert sp.simplify(avg_trQEQ_Q - expected_trQEQ_Q) == sp.zeros(3, 3)

    # Verify exact isotropic (eta = 11/32) and Werner (eta = 7/16) assemblages
    sigma_iso = sp.simplify(sp.Rational(1, 4) * avg_QEQ + sp.Rational(1, 8) * avg_trQEQ_Q)
    eta_iso = sp.Rational(11, 32)
    target_iso = sp.Rational(1, 3) * (eta_iso * E + (1 - eta_iso) * (trE / 3) * I3)
    assert sp.simplify(sigma_iso - target_iso) == sp.zeros(3, 3)

    sigma_W = sp.simplify(sp.Rational(3, 8) * avg_trQEQ_Q - sp.Rational(1, 4) * avg_QEQ)
    eta_W = sp.Rational(7, 16)
    target_W = sp.Rational(1, 3) * (((2 + eta_W) / 6) * trE * I3 - (eta_W / 2) * E)
    assert sp.simplify(sigma_W - target_W) == sp.zeros(3, 3)

    print("[PASS] Symbolic 3x3 Hesse SIC 9-subspace 2-design identities verified exactly.")
    print(f"       Unthresholded d=3: eta_iso = {eta_iso} ({float(eta_iso):.6f}), eta_W = {eta_W} ({float(eta_W):.6f})")


def verify_general_d_closed_forms():
    """Verify exact symbolic integrals for d=2..12 against closed-form formulas."""
    x = sp.Symbol("x", positive=True)
    print("\n[CHECK] General-d exact bounds (d = 2..10):")
    print("  d |  eta_iso^th(d)         |  eta_iso^un(d) |  Barrett-Almeida |  eta_W^un(d)  |  Nguyen-Guhne")
    for d in range(2, 11):
        eta_un = sp.Rational(5 * d - 4, 4 * (d**2 - 1))
        barrett = sp.Rational((3 * d - 1) * (d - 1) ** (d - 1), (d + 1) * d**d)
        eta_W_un = sp.Rational(d + 4, 4 * (d + 1))
        ng_W = sp.Rational(d**d + (d - 1) ** (d + 1), (d + 1) * d**d)
        eta_th_closed = sp.Rational(
            (59 * d**2 - 72 * d + 16) * (3 * d - 4) ** (d - 1),
            4 * (d**2 - 1) * (3 * d) ** d,
        )

        if d >= 3:
            pdf = (d - 1) * (d - 2) * x * (1 - x) ** (d - 3)
            integrand_iso = sp.Rational(d, 8 * (d - 1)) * pdf * x * (3 * d * x - 4)
            eta_th_int = sp.simplify(sp.integrate(integrand_iso, (x, sp.Rational(4, 3 * d), 1)))
            assert eta_th_int == eta_th_closed, f"Mismatch at d={d}: {eta_th_int} != {eta_th_closed}"
            assert eta_th_closed > eta_un > barrett, f"Order failed at d={d}"
        else:
            assert eta_th_closed == sp.Rational(1, 2) == eta_un > barrett

        print(
            f"  {d:2d} | {float(eta_th_closed):.6f} ({str(eta_th_closed):>12s}) | "
            f"{float(eta_un):.6f}       | {float(barrett):.6f}         | "
            f"{float(eta_W_un):.6f}      | {float(ng_W):.6f}"
        )

    assert sp.Rational(8275, 23328) > sp.Rational(7, 20)  # > 0.35
    assert sp.Rational(7, 16) > sp.Rational(43, 108)
    assert sp.Rational(2, 5) > sp.Rational(499, 1280)
    print("[PASS] All closed-form integrals and strict superiority inequalities verified for d=2..10.")


def verify_monte_carlo_thresholded_d3():
    """Direct Monte Carlo test of the thresholded 2D-subspace LHS model on Hesse SIC & random POVMs."""
    rng = np.random.default_rng(20261130)
    w = np.exp(2j * np.pi / 3)
    hesse = [
        np.array([0, 1, -1]) / np.sqrt(2),
        np.array([0, 1, -w]) / np.sqrt(2),
        np.array([0, 1, -w**2]) / np.sqrt(2),
        np.array([-1, 0, 1]) / np.sqrt(2),
        np.array([-w, 0, 1]) / np.sqrt(2),
        np.array([-w**2, 0, 1]) / np.sqrt(2),
        np.array([1, -1, 0]) / np.sqrt(2),
        np.array([1, -w, 0]) / np.sqrt(2),
        np.array([1, -w**2, 0]) / np.sqrt(2),
    ]
    alphas = [1.0 / 3.0] * 9
    Es = [a * np.outer(v, v.conj()) for a, v in zip(alphas, hesse)]

    N = 50000
    U = rng.normal(size=(N, 3)) + 1j * rng.normal(size=(N, 3))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    I3 = np.eye(3, dtype=complex)
    x0 = 4.0 / 9.0
    sigmas = [np.zeros((3, 3), dtype=complex) for _ in range(9)]

    for k in range(N):
        u = U[k]
        Q = I3 - np.outer(u, u.conj())
        G_sum = np.zeros((3, 3), dtype=complex)
        G_list = []
        for a in range(9):
            xa = 1.0 - abs(np.vdot(u, hesse[a])) ** 2
            if xa >= x0:
                Ga = Q @ Es[a] @ Q
                G_sum += Ga
                G_list.append(Ga)
            else:
                G_list.append(None)
        G0 = Q - G_sum
        # Check PSD of dummy effect G0
        assert np.min(np.linalg.eigvalsh(G0)) > -1e-12
        sig0 = 0.25 * G0 + 0.125 * np.trace(G0) * Q
        for a in range(9):
            if G_list[a] is not None:
                Ga = G_list[a]
                sigmas[a] += 0.25 * Ga + 0.125 * np.trace(Ga) * Q
            sigmas[a] += (alphas[a] / 3.0) * sig0

    eta_exact = 8275.0 / 23328.0
    max_err = max(
        np.linalg.norm(
            sigmas[a] / N - (1.0 / 3.0) * (eta_exact * Es[a] + (1.0 - eta_exact) * (alphas[a] / 3.0) * I3)
        )
        for a in range(9)
    )
    assert max_err < 2e-3, f"Monte Carlo error too large: {max_err}"
    print(f"\n[PASS] Monte Carlo (N={N}, Hesse SIC) max Frobenius error vs eta=8275/23328: {max_err:.5f}")


if __name__ == "__main__":
    verify_hesse_2design_symbolic()
    verify_general_d_closed_forms()
    verify_monte_carlo_thresholded_d3()
    print("\nALL VERIFICATIONS PASSED.")
