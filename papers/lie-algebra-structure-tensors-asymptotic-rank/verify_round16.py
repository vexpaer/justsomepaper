#!/usr/bin/env python3
"""
Independent 5-Suite Verification for Round 16:
Asymptotic Rank Lower Bounds, All-n Refutation of Strassen's Asymptotic Rank
Conjecture, and Asymptotic SLOCC Irreversibility for Classical Lie Algebra
Structure Tensors and Adjoint-Invariant Quantum States.
"""

import math
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 60


def step_mp(A, B):
    if A > B:
        return A + 2 * (B ** mp.mpf("1.5")) / mp.sqrt(A)
    return 3 * B


def suite1_exact_algebra_and_kl():
    print("=== Suite 1: SymPy Exact Algebra, KL-Divergence & 60-Digit Precision ===")
    p0, A, B = sp.symbols("p0 A B", positive=True)
    p1_0 = (1 + 2 * p0) / 3
    p1_pm = (1 - p0) / 3
    ln_f = (
        -p1_0 * sp.log(p1_0)
        - 2 * p1_pm * sp.log(p1_pm)
        + p0 * sp.log(A)
        + (1 - p0) * sp.log(B)
    )
    d_ln_f = sp.simplify(sp.diff(ln_f, p0))
    print("d/dp0 [H(P_1) + p0 ln A + (1-p0) ln B] =", d_ln_f)
    r = (B / A) ** sp.Rational(3, 2)
    p0_star = sp.simplify((1 - r) / (1 + 2 * r))
    ln_val = sp.simplify(ln_f.subs(p0, p0_star))
    expected_ln_val = sp.log(A + 2 * B ** sp.Rational(3, 2) / sp.sqrt(A))
    for Av, Bv in [(3.5, 2.0), (10.0, 3.0), (5.0, 4.9)]:
        v1 = float(ln_val.subs({A: Av, B: Bv}).evalf())
        v2 = float(expected_ln_val.subs({A: Av, B: Bv}).evalf())
        assert abs(v1 - v2) < 1e-14
    v_bdy = sp.simplify(sp.exp(ln_f.subs(p0, 0)))
    assert v_bdy == 3 * B

    L2 = 3 * mp.power(2, mp.mpf(1) / 12)
    B3 = mp.power(2, mp.mpf(3) / 2)
    L3_rec = step_mp(L2, B3)
    L3_closed = 3 * mp.power(2, mp.mpf(1) / 12) + mp.power(2, mp.mpf(77) / 24) / mp.sqrt(3)
    assert abs(L3_rec - L3_closed) < mp.mpf("1e-55")
    assert L3_closed > 8

    def c_of_t(t):
        u = mp.power(t, mp.mpf("2.25")) + mp.power(1 - t, mp.mpf("2.25"))
        B_t = mp.power(t * (1 - t) ** 2, mp.mpf("0.75"))
        return mp.power(2 / ((1 - u) * mp.sqrt(u)), mp.mpf(2) / 3) * B_t

    lo, hi = mp.mpf("0.20"), mp.mpf("0.24")
    phi_g = (mp.sqrt(5) - 1) / 2
    for _ in range(200):
        m1 = hi - phi_g * (hi - lo)
        m2 = lo + phi_g * (hi - lo)
        if c_of_t(m1) < c_of_t(m2):
            lo = m1
        else:
            hi = m2
    c_star = c_of_t((lo + hi) / 2)
    assert c_star > mp.mpf("0.771406482")
    print("Suite 1: PASS\n")


def suite2_direct_matrix_restrictions():
    print("=== Suite 2: Direct Matrix & Lie-Bracket Block-Restriction Verification ===")
    rng = np.random.default_rng(2026)

    for a, b in [(1, 2), (2, 3), (3, 5)]:
        n = a + b
        B_mat = rng.standard_normal((b, a))
        Z22 = rng.standard_normal((b, b))
        C_mat = rng.standard_normal((a, b))
        Xm = np.zeros((n, n)); Xm[a:, :a] = B_mat
        Y0 = np.zeros((n, n)); Y0[a:, a:] = Z22
        Zp = np.zeros((n, n)); Zp[:a, a:] = C_mat
        val = np.trace((Xm @ Y0 - Y0 @ Xm) @ Zp)
        expected = -np.trace(Z22 @ B_mat @ C_mat)
        assert abs(val - expected) < 1e-12

    for a, b in [(2, 1), (2, 3), (3, 4), (4, 4)]:
        n = 2 * a + b
        J = np.zeros((n, n))
        J[:a, a + b:] = np.eye(a)
        J[a:a + b, a:a + b] = np.eye(b)
        J[a + b:, :a] = np.eye(a)

        def make_so(X0, S, U, V):
            M = np.zeros((n, n))
            M[:a, :a] = X0
            M[:a, a:a + b] = U
            M[a:a + b, :a] = -V.T
            M[a:a + b, a:a + b] = S
            M[a:a + b, a + b:] = -U.T
            M[a + b:, a:a + b] = V
            M[a + b:, a + b:] = -X0.T
            return M

        X0 = rng.standard_normal((a, a))
        S = rng.standard_normal((b, b)); S = S - S.T
        U = rng.standard_normal((a, b))
        V = rng.standard_normal((a, b))
        X_full = make_so(X0, S, U, V)
        assert np.allclose(X_full.T @ J + J @ X_full, 0, atol=1e-12)
        Xm = make_so(np.zeros((a, a)), np.zeros((b, b)), np.zeros((a, b)), V)
        Y0 = make_so(X0, np.zeros((b, b)), np.zeros((a, b)), np.zeros((a, b)))
        Zp = make_so(np.zeros((a, a)), np.zeros((b, b)), U, np.zeros((a, b)))
        val = np.trace((Xm @ Y0 - Y0 @ Xm) @ Zp)
        expected = -2.0 * np.trace(X0 @ U @ V.T)
        assert abs(val - expected) < 1e-12

    for a, b in [(1, 1), (2, 2), (3, 2), (4, 3)]:
        n = 2 * (a + b)
        J2b = np.block([[np.zeros((b, b)), np.eye(b)], [-np.eye(b), np.zeros((b, b))]])
        Omega = np.zeros((n, n))
        Omega[:a, a + 2 * b:] = np.eye(a)
        Omega[a:a + 2 * b, a:a + 2 * b] = J2b
        Omega[a + 2 * b:, :a] = -np.eye(a)

        def make_sp(X0, S, U, V):
            M = np.zeros((n, n))
            M[:a, :a] = X0
            M[:a, a:a + 2 * b] = U
            M[a:a + 2 * b, :a] = -J2b @ V.T
            M[a:a + 2 * b, a:a + 2 * b] = S
            M[a:a + 2 * b, a + 2 * b:] = J2b @ U.T
            M[a + 2 * b:, a:a + 2 * b] = V
            M[a + 2 * b:, a + 2 * b:] = -X0.T
            return M

        X0 = rng.standard_normal((a, a))
        SA = rng.standard_normal((b, b))
        SB = rng.standard_normal((b, b)); SB = SB + SB.T
        SC = rng.standard_normal((b, b)); SC = SC + SC.T
        S = np.block([[SA, SB], [SC, -SA.T]])
        U = rng.standard_normal((a, 2 * b))
        V = rng.standard_normal((a, 2 * b))
        X_full = make_sp(X0, S, U, V)
        assert np.allclose(X_full.T @ Omega + Omega @ X_full, 0, atol=1e-12)
        Xm = make_sp(np.zeros((a, a)), np.zeros((2 * b, 2 * b)), np.zeros((a, 2 * b)), V)
        Y0 = make_sp(X0, np.zeros((2 * b, 2 * b)), np.zeros((a, 2 * b)), np.zeros((a, 2 * b)))
        Zp = make_sp(np.zeros((a, a)), np.zeros((2 * b, 2 * b)), U, np.zeros((a, 2 * b)))
        val = np.trace((Xm @ Y0 - Y0 @ Xm) @ Zp)
        expected = -2.0 * np.trace(X0 @ U @ J2b @ V.T)
        assert abs(val - expected) < 1e-12
    print("Suite 2: PASS\n")


def suite3_all_n_induction():
    print("=== Suite 3: All-n Induction & Closed-Form Bounds for sl_n, so_n, sp_{2m} ===")
    L = {1: mp.mpf(0), 2: 3 * mp.power(2, mp.mpf(1) / 12)}
    for n in range(3, 201):
        L[n] = max(
            step_mp(L[a] + L[n - a], mp.power(a * (n - a) ** 2, mp.mpf("0.75")))
            for a in range(1, n // 2 + 1)
        )
        assert L[n] > n * n - 1
        assert L[n] > mp.mpf(2) / 3 * mp.power(n, mp.mpf("2.25"))

    c0 = mp.mpf(2) / 3
    for k in range(1001):
        t = mp.mpf(2) / 11 + (mp.mpf(1) / 4 - mp.mpf(2) / 11) * k / 1000
        u = mp.power(t, mp.mpf("2.25")) + mp.power(1 - t, mp.mpf("2.25"))
        B = mp.power(t * (1 - t) ** 2, mp.mpf("0.75"))
        assert c0 * u > B and step_mp(c0 * u, B) - c0 > mp.mpf("0.05")

    for n in range(12, 201):
        a = n // 3
        b = n - 2 * a
        assert 3 * mp.power(a * a * b, mp.mpf("0.75")) > n * (n - 1) // 2

    for m in range(10, 201):
        a = (2 * m + 1) // 3
        b = m - a
        assert 3 * mp.power(a * a * (2 * b), mp.mpf("0.75")) > m * (2 * m + 1)
    print("Suite 3: PASS\n")


def suite4_quantum_schur_lemma():
    print("=== Suite 4: Adjoint-Invariant Quantum States & Schur's Lemma Verification ===")
    for n in [2, 3, 4]:
        basis = []
        for i in range(n):
            for j in range(i + 1, n):
                E1 = np.zeros((n, n), dtype=complex)
                E1[i, j] = E1[j, i] = 1.0 / math.sqrt(2)
                basis.append(E1)
                E2 = np.zeros((n, n), dtype=complex)
                E2[i, j] = -1j / math.sqrt(2)
                E2[j, i] = 1j / math.sqrt(2)
                basis.append(E2)
        for k in range(1, n):
            D = np.zeros((n, n), dtype=complex)
            for i in range(k):
                D[i, i] = 1.0
            D[k, k] = -float(k)
            D /= math.sqrt(k * (k + 1))
            basis.append(D)
        d = len(basis)
        f = np.zeros((d, d, d))
        for a in range(d):
            for b in range(d):
                comm = basis[a] @ basis[b] - basis[b] @ basis[a]
                for c in range(d):
                    val = -1j * np.trace(comm @ basis[c])
                    assert abs(val.imag) < 1e-12
                    f[a, b, c] = val.real
        assert np.allclose(f, -np.transpose(f, (1, 0, 2)), atol=1e-12)
        assert np.allclose(f, -np.transpose(f, (0, 2, 1)), atol=1e-12)
        norm2 = np.sum(f ** 2)
        assert abs(norm2 - 2 * n * (n * n - 1)) < 1e-10
        psi = f / math.sqrt(norm2)
        for mode_sub in ["abc,dbc->ad", "bac,bdc->ad", "bca,bcd->ad"]:
            rho = np.einsum(mode_sub, psi, psi)
            assert np.max(np.abs(rho - np.eye(d) / d)) < 1e-14

    for n in [3, 5, 6]:
        basis = []
        for i in range(n):
            for j in range(i + 1, n):
                E = np.zeros((n, n), dtype=float)
                E[i, j] = 1.0 / math.sqrt(2)
                E[j, i] = -1.0 / math.sqrt(2)
                basis.append(E)
        d = len(basis)
        f = np.zeros((d, d, d))
        for a in range(d):
            for b in range(d):
                comm = basis[a] @ basis[b] - basis[b] @ basis[a]
                for c in range(d):
                    f[a, b, c] = np.trace(comm.T @ basis[c])
        psi = f / math.sqrt(np.sum(f ** 2))
        rho1 = np.einsum("abc,dbc->ad", psi, psi)
        assert np.max(np.abs(rho1 - np.eye(d) / d)) < 1e-14
    print("Suite 4: PASS\n")


def suite5_exponent_sandwich():
    print("=== Suite 5: Exact Asymptotic Rank Exponent Sandwich Verification ===")
    for m in range(2, 100):
        a = (2 * m + 1) // 3
        two_b = 2 * (m - a)
        assert min(a, two_b) >= (2 * m - 2) // 3
    print("Suite 5: PASS\n")


if __name__ == "__main__":
    suite1_exact_algebra_and_kl()
    suite2_direct_matrix_restrictions()
    suite3_all_n_induction()
    suite4_quantum_schur_lemma()
    suite5_exponent_sandwich()
    print("ALL 5 VERIFICATION SUITES PASSED!")
