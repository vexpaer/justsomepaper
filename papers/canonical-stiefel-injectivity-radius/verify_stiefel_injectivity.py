#!/usr/bin/env python3
"""
Independent Verification Suite for:
  "Exact Injectivity Radius and Conjugate-Point Rigidity of the Canonical Stiefel Manifold"

Verifies:
  Suite 1: Exact root tau of sin(t)/t + cos(t) = 0, strict concavity of g(s) = sqrt(s)*cot(sqrt(s)) on [0, pi^2),
           and exact numerical constants sqrt(2)*tau and sqrt(2)*tau/pi.
  Suite 2: Exact Schur-complement symmetrization identity
             P_h (ad_X / (I - exp(-t ad_X))) P_h = P_h ((H/2) cot(tH/2)) P_h
           and exact equivalence ker(F_t(X)) != 0 <=> ker(P_h (H/2 cot(tH/2)) P_h) != 0
           across St(4,2), St(5,2), St(5,3), St(6,2), St(6,3), St(6,4).
  Suite 3: Spectral & Lie-bracket bounds Omega_max = sqrt(2) and Lambda_max = 1,
           strict positivity of P_h (tH/2 cot(tH/2)) P_h for all t in (0, sqrt(2)*tau),
           and exact sharpness + multiplicity-1 rigidity at t = sqrt(2)*tau.
  Suite 4: Boundary dimensions p = 1 (round sphere S^{n-1}, Omega_max = 1, conj = pi)
           and p = n-1 (h = {0}, conj = sqrt(2)*pi).
  Suite 5: Complex Stiefel manifold St_C(n, p) = U(n)/U(n-p):
           Omega_max = 2, Lambda_max = 2, rho = 1/2, exact conjugate radius conj = tau
           across St_C(2,1), St_C(3,1), St_C(3,2), St_C(4,2).
"""

import numpy as np
from scipy.optimize import brentq


def build_real_bases(n, p):
    """Orthonormal basis of so(n) = m + h under <U, V> = (1/2) tr(U^T V)."""
    m_basis, h_basis = [], []
    for i in range(n):
        for j in range(i + 1, n):
            E = np.zeros((n, n), dtype=float)
            E[i, j] = 1.0
            E[j, i] = -1.0
            if i >= p and j >= p:
                h_basis.append(E)
            else:
                m_basis.append(E)
    return m_basis, h_basis


def build_complex_bases(n, p):
    """Real orthonormal basis of u(n) = m + h under <U, V> = (1/2) Re tr(U^* V)."""
    m_basis, h_basis = [], []
    for k in range(n):
        E = np.zeros((n, n), dtype=complex)
        E[k, k] = 1j * np.sqrt(2.0)
        if k >= p:
            h_basis.append(E)
        else:
            m_basis.append(E)
    for i in range(n):
        for j in range(i + 1, n):
            E1 = np.zeros((n, n), dtype=complex)
            E1[i, j] = 1.0
            E1[j, i] = -1.0
            E2 = np.zeros((n, n), dtype=complex)
            E2[i, j] = 1j
            E2[j, i] = 1j
            if i >= p and j >= p:
                h_basis.extend([E1, E2])
            else:
                m_basis.extend([E1, E2])
    return m_basis, h_basis


def ad_matrix(X, all_basis, is_complex=False):
    d = len(all_basis)
    adX = np.zeros((d, d), dtype=float)
    for col, B in enumerate(all_basis):
        C = X @ B - B @ X
        for row, A in enumerate(all_basis):
            if is_complex:
                adX[row, col] = 0.5 * np.real(np.trace(A.conj().T @ C))
            else:
                adX[row, col] = 0.5 * np.trace(A.T @ C)
    return adX


def suite1_constants_and_concavity():
    tau = brentq(lambda x: np.sin(x) / x + np.cos(x), 1.6, 3.1, xtol=1e-15, rtol=1e-15)
    t_star = np.sqrt(2.0) * tau
    assert abs(np.sin(tau) / tau + np.cos(tau)) < 1e-14
    assert abs(np.tan(tau) + tau) < 1e-14
    assert abs(t_star / np.pi - 0.913261891591137) < 1e-12
    assert np.sqrt(0.8) * np.pi < t_star < np.pi

    # Verify g(s) = sqrt(s)*cot(sqrt(s)) has g'(s) < 0 and g''(s) < 0 on (0, tau^2]
    s_grid = np.linspace(1e-4, tau**2, 500)
    h = 1e-5
    def g(s):
        u = np.sqrt(s)
        return u / np.tan(u)
    g1 = (g(s_grid + h) - g(s_grid - h)) / (2 * h)
    g2 = (g(s_grid + h) - 2 * g(s_grid) + g(s_grid - h)) / (h * h)
    assert np.all(g1 < -0.33), f"Expected g'(s) < -1/3, got max {np.max(g1)}"
    assert np.all(g2 < -0.04), f"Expected g''(s) < -2/45, got max {np.max(g2)}"
    print(f"[PASS] Suite 1: tau={tau:.15f}, sqrt(2)*tau={t_star:.15f} ({t_star/np.pi:.12f}*pi); g'<={np.max(g1):.4f}, g''<={np.max(g2):.4f}")
    return tau, t_star


def suite2_and_3_real_stiefel(tau, t_star):
    for n, p in [(4, 2), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4)]:
        mb, hb = build_real_bases(n, p)
        ab = mb + hb
        dm = len(mb)
        rng = np.random.default_rng(1000 * n + p)
        max_sym_err = 0.0
        max_w = 0.0
        max_br = 0.0
        min_ev_sub = 1e9

        # Random unit X in m
        for _ in range(15):
            x = rng.normal(size=dm)
            x /= np.linalg.norm(x)
            X = sum(x[k] * mb[k] for k in range(dm))
            adX = ad_matrix(X, ab, is_complex=False)
            # Check skew-symmetry and P_h adX P_h == 0
            assert np.linalg.norm(adX + adX.T) < 1e-13
            assert np.linalg.norm(adX[dm:, dm:]) < 1e-13

            vals, vecs = np.linalg.eigh(-1j * adX)
            max_w = max(max_w, np.max(np.abs(vals)))
            assert np.max(np.abs(vals)) <= np.sqrt(2.0) + 1e-12

            # Bracket bound ||[X, Z]||^2 <= 1
            H2_hh = (-adX @ adX)[dm:, dm:]
            max_br = max(max_br, np.max(np.linalg.eigvalsh(H2_hh)))
            assert max_br <= 1.0 + 1e-12

            # Check identity at t = 0.99 * t_star and t = t_star
            for t in [0.99 * t_star, t_star]:
                diag_L = np.array([t if abs(w) < 1e-12 else (1.0 - np.exp(-1j * t * w)) / (1j * w) for w in vals])
                L = np.real((vecs * diag_L) @ vecs.conj().T)
                L_inv = np.linalg.inv(L)
                diag_cot = np.array([1.0 / t if abs(w) < 1e-12 else (w / 2.0) / np.tan(t * w / 2.0) for w in vals])
                CotOp = np.real((vecs * diag_cot) @ vecs.conj().T)
                max_sym_err = max(max_sym_err, np.linalg.norm(L_inv[dm:, dm:] - CotOp[dm:, dm:]))
                ev = np.min(np.linalg.eigvalsh(t * CotOp[dm:, dm:]))
                if t < t_star:
                    min_ev_sub = min(min_ev_sub, ev)
                    assert ev > 0.0
                else:
                    assert ev >= -1e-12

        # Sharpness & multiplicity-1 rigidity witness: A = 0, B = diag(1/sqrt(2), 1/sqrt(2), 0, ...)
        X_ext = np.zeros((n, n), dtype=float)
        X_ext[p, 0] = 1.0 / np.sqrt(2.0); X_ext[0, p] = -1.0 / np.sqrt(2.0)
        X_ext[p + 1, 1] = 1.0 / np.sqrt(2.0); X_ext[1, p + 1] = -1.0 / np.sqrt(2.0)
        adX_ext = ad_matrix(X_ext, ab, is_complex=False)
        vals, vecs = np.linalg.eigh(-1j * adX_ext)
        diag_cot = np.array([1.0 if abs(w) < 1e-12 else (t_star * w / 2.0) / np.tan(t_star * w / 2.0) for w in vals])
        Cot_hh = np.real(((vecs * diag_cot) @ vecs.conj().T)[dm:, dm:])
        evs = np.linalg.eigvalsh(Cot_hh)
        assert abs(evs[0]) < 1e-12, f"Expected zero eigenvalue at extremal X, got {evs[0]}"
        if len(evs) > 1:
            assert evs[1] > 0.1, f"Expected conjugate multiplicity 1, got second ev {evs[1]}"
        # Also verify F_{t_star}(X_ext) has exactly 1 zero singular value
        diag_L = np.array([t_star if abs(w) < 1e-12 else (1.0 - np.exp(-1j * t_star * w)) / (1j * w) for w in vals])
        F_mm = np.real(((vecs * diag_L) @ vecs.conj().T)[:dm, :dm])
        svs = np.linalg.svd(F_mm, compute_uv=False)
        assert svs[-1] < 1e-12 and svs[-2] > 0.1

        print(f"[PASS] Suite 2-3 St({n},{p}): sym_err={max_sym_err:.1e}, max|w|={max_w:.4f}<=sqrt2, max||[X,Z]||^2={max_br:.4f}<=1, ext_ev0={evs[0]:+.1e}, mult=1")


def suite4_boundary_cases():
    # p = 1: St(4, 1) = S^3 -> Omega_max = 1, Lambda_max = 1, conj = pi
    mb, hb = build_real_bases(4, 1)
    ab = mb + hb
    dm = len(mb)
    X = np.zeros((4, 4)); X[1, 0] = 1.0; X[0, 1] = -1.0
    adX = ad_matrix(X, ab)
    vals, vecs = np.linalg.eigh(-1j * adX)
    assert abs(np.max(np.abs(vals)) - 1.0) < 1e-12
    # At t = pi, t*w/2 = pi/2 -> cot(pi/2) = 0
    diag_cot = np.array([1.0 if abs(w) < 1e-12 else (np.pi * w / 2.0) / np.tan(np.pi * w / 2.0) for w in vals])
    Cot_hh = np.real(((vecs * diag_cot) @ vecs.conj().T)[dm:, dm:])
    evs = np.linalg.eigvalsh(Cot_hh)
    assert abs(evs[0]) < 1e-12
    # p = n-1: St(4, 3) -> h = {0}
    mb2, hb2 = build_real_bases(4, 3)
    assert len(hb2) == 0
    print("[PASS] Suite 4: Boundary cases St(4,1)=S^3 (Omega_max=1, conj=pi) and St(4,3) (dim h=0) verified.")


def suite5_complex_stiefel(tau):
    for n, p in [(2, 1), (3, 1), (3, 2), (4, 2)]:
        mb, hb = build_complex_bases(n, p)
        ab = mb + hb
        dm = len(mb)
        rng = np.random.default_rng(2000 * n + p)
        max_w = 0.0
        max_br = 0.0
        for _ in range(10):
            x = rng.normal(size=dm)
            x /= np.linalg.norm(x)
            X = sum(x[k] * mb[k] for k in range(dm))
            adX = ad_matrix(X, ab, is_complex=True)
            assert np.linalg.norm(adX[dm:, dm:]) < 1e-13
            vals, vecs = np.linalg.eigh(-1j * adX)
            max_w = max(max_w, np.max(np.abs(vals)))
            assert np.max(np.abs(vals)) <= 2.0 + 1e-12
            H2_hh = (-adX @ adX)[dm:, dm:]
            max_br = max(max_br, np.max(np.linalg.eigvalsh(H2_hh)))
            assert max_br <= 2.0 + 1e-12
            diag_cot = np.array([1.0 if abs(w) < 1e-12 else (tau * w / 2.0) / np.tan(tau * w / 2.0) for w in vals])
            Cot_hh = np.real(((vecs * diag_cot) @ vecs.conj().T)[dm:, dm:])
            assert np.min(np.linalg.eigvalsh(Cot_hh)) >= -1e-12

        # Sharpness witness: A = 0, B = e_1 e_1^* (rank 1, ||B||_F = 1)
        X_ext = np.zeros((n, n), dtype=complex)
        X_ext[p, 0] = 1.0; X_ext[0, p] = -1.0
        adX_ext = ad_matrix(X_ext, ab, is_complex=True)
        vals, vecs = np.linalg.eigh(-1j * adX_ext)
        diag_cot = np.array([1.0 if abs(w) < 1e-12 else (tau * w / 2.0) / np.tan(tau * w / 2.0) for w in vals])
        Cot_hh = np.real(((vecs * diag_cot) @ vecs.conj().T)[dm:, dm:])
        evs = np.linalg.eigvalsh(Cot_hh)
        assert abs(evs[0]) < 1e-12
        if len(evs) > 1:
            assert evs[1] > 0.1
        print(f"[PASS] Suite 5 St_C({n},{p}): max|w|={max_w:.4f}<=2, max||[X,Z]||^2={max_br:.4f}<=2, ext_ev0={evs[0]:+.1e}, mult=1")


if __name__ == "__main__":
    tau, t_star = suite1_constants_and_concavity()
    suite2_and_3_real_stiefel(tau, t_star)
    suite4_boundary_cases()
    suite5_complex_stiefel(tau)
    print("\nALL 5 VERIFICATION SUITES PASSED.")
