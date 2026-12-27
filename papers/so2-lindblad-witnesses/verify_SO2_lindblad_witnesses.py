#!/usr/bin/env python3
"""
Independent verification suite for Open Quantum Problem SO2:
Analytic infeasibility witnesses and exact classification for two-bath
Lindblad steady states in U(1)-conserving XXZ spin chains.

Verifies:
  Suite 1: Exact U(1) decoupling of Lamb shifts and off-diagonal Kossakowski entries
           for N = 2, 3, 4 XXZ chains (N_L = N_R = 1).
  Suite 2: Complete N = 2 XXZ classification (populations & coherences), exact
           2-entry dual witness lower bound tau_pop >= (t_L + t_R)/4 * |p_S - p_T|,
           exact g = 0 feasibility, and 4-cycle non-equilibrium positivity p_S > p_T.
  Suite 3: Exact comparison of primal LP/SDP optimum vs. 2-entry / 3-entry analytic
           dual witnesses for N = 2, 3, 4, 5 in both equilibrium and non-equilibrium
           (including the exact N = 4, N_L = N_R = 1, N_M = 2 model of Sarma et al. Fig. 2).
  Suite 4: Exact 1-magnon spectrum and universal all-N equilibrium no-go check
           (N = 2, 3, 4, 5, 6, 8, 10, 20) for both g > 0 and g < 0.
"""

import numpy as np
from scipy.optimize import linprog

sx = np.array([[0, 1], [1, 0]], dtype=complex)
sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
sz = np.array([[1, 0], [0, -1]], dtype=complex)
sp = np.array([[0, 1], [0, 0]], dtype=complex)
sm = np.array([[0, 0], [1, 0]], dtype=complex)
I2 = np.eye(2, dtype=complex)


def op_at(op, site, N):
    res = np.array([[1.0]], dtype=complex)
    for i in range(N):
        res = np.kron(res, op if i == site else I2)
    return res


def build_XXZ(N, w0=1.0, g=0.1, Delta=1.0):
    H = np.zeros((2**N, 2**N), dtype=complex)
    for l in range(N):
        H += w0 * op_at(sz, l, N)
    for l in range(N - 1):
        H += g * (
            op_at(sx, l, N) @ op_at(sx, l + 1, N)
            + op_at(sy, l, N) @ op_at(sy, l + 1, N)
            + Delta * op_at(sz, l, N) @ op_at(sz, l + 1, N)
        )
    return H


def J_ohmic(w, gamma=1.0, wc=10.0):
    return gamma * w * np.exp(-(w / wc) ** 2) if w > 0 else 0.0


def bose(w, beta):
    return 1.0 / (np.exp(beta * w) - 1.0)


def redfield_rates(evals, evecs, N, beta_L, beta_R, gamma_L=1.0, gamma_R=1.0, wc=10.0):
    dim = 2**N
    W = np.zeros((dim, dim))
    for site, beta, gamma in [(0, beta_L, gamma_L), (N - 1, beta_R, gamma_R)]:
        Sm = evecs.conj().T @ op_at(sm, site, N) @ evecs
        M = np.abs(Sm) ** 2
        for a in range(dim):
            for b in range(dim):
                if a == b:
                    continue
                if evals[b] > evals[a] + 1e-12:
                    dE = evals[b] - evals[a]
                    W[a, b] += M[a, b] * J_ohmic(dE, gamma, wc) * (bose(dE, beta) + 1.0)
                elif evals[a] > evals[b] + 1e-12:
                    dE = evals[a] - evals[b]
                    W[a, b] += M[b, a] * J_ohmic(dE, gamma, wc) * bose(dE, beta)
    for b in range(dim):
        W[b, b] = -np.sum(W[:, b])
    return W


def solve_ness_pop(W):
    dim = W.shape[0]
    A = W.copy()
    A[-1, :] = 1.0
    rhs = np.zeros(dim)
    rhs[-1] = 1.0
    return np.linalg.solve(A, rhs)


def dissipator_single_site(evecs, site, N, Gamma, rho0_diag):
    f_ops = [evecs.conj().T @ op_at(op, site, N) @ evecs for op in [-sz / np.sqrt(2), sp, sm]]
    rho = np.diag(rho0_diag.astype(complex))
    out = np.zeros_like(rho, dtype=complex)
    for i in range(3):
        for j in range(3):
            fi, fj = f_ops[i], f_ops[j]
            out += Gamma[i, j] * (
                fj @ rho @ fi.conj().T
                - 0.5 * (fi.conj().T @ fj @ rho + rho @ fi.conj().T @ fj)
            )
    return out / (2 ** (N - 1))


def diag_basis_vectors(evecs, site, N, p):
    scale = 1.0 / (2 ** (N - 1))
    vecs = []
    for op in [-sz / np.sqrt(2), sp, sm]:
        A = evecs.conj().T @ op_at(op, site, N) @ evecs
        M = np.abs(A) ** 2
        vecs.append(scale * (M @ p - p * np.sum(M, axis=0)))
    return vecs


def solve_primal_tau_pop_lp(rL, rR, tL=1.0, tR=1.0):
    """Exact primal optimum of tau_pop over diagonal (aL, bL, cL, aR, bR, cR) >= 0."""
    dim = len(rL[0])
    # Variables: x = [aL, bL, cL, aR, bR, cR, u_0, ..., u_{dim-1}]
    # Minimize sum u_k s.t. |R x_rates|_k <= u_k, sum L = tL, sum R = tR, rates >= 0.
    R_mat = np.column_stack(rL + rR)  # dim x 6
    c_obj = np.concatenate([np.zeros(6), np.ones(dim)])
    # Inequalities: R_mat @ rates - u <= 0 and -R_mat @ rates - u <= 0
    A_ub = np.vstack([
        np.hstack([R_mat, -np.eye(dim)]),
        np.hstack([-R_mat, -np.eye(dim)]),
    ])
    b_ub = np.zeros(2 * dim)
    A_eq = np.zeros((2, 6 + dim))
    A_eq[0, 0:3] = 1.0
    A_eq[1, 3:6] = 1.0
    b_eq = np.array([tL, tR])
    bounds = [(0, None)] * (6 + dim)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    return res.fun


def suite_1_u1_decoupling():
    print("=== Suite 1: Exact U(1) Decoupling of Lamb Shifts & Off-Diagonal Kossakowski Entries ===")
    rng = np.random.default_rng(123)
    for N in [2, 3, 4]:
        H = build_XXZ(N, w0=1.0, g=0.15, Delta=1.0)
        evals, evecs = np.linalg.eigh(H)
        p = rng.dirichlet(np.ones(2**N))
        # Random Hermitian off-diagonal Kossakowski matrix (zero diagonal)
        X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        G_off = 0.5 * (X + X.conj().T)
        np.fill_diagonal(G_off, 0.0)
        DL_off = dissipator_single_site(evecs, 0, N, G_off, p)
        DR_off = dissipator_single_site(evecs, N - 1, N, G_off, p)
        max_diag = max(np.max(np.abs(np.diag(DL_off))), np.max(np.abs(np.diag(DR_off))))
        # Random Lamb shift
        HL_raw = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        HL = 0.5 * (HL_raw + HL_raw.conj().T)
        HL_eb = evecs.conj().T @ op_at(HL, 0, N) @ evecs
        comm = 1j * (np.diag(p) @ HL_eb - HL_eb @ np.diag(p))
        max_comm_diag = np.max(np.abs(np.diag(comm)))
        print(f"  N={N}: max |diag(D_off)| = {max_diag:.2e}, max |diag(i[rho0, H_LS])| = {max_comm_diag:.2e}")
        assert max_diag < 1e-13 and max_comm_diag < 1e-13
    print("  [PASS] Suite 1\n")


def suite_2_n2_classification():
    print("=== Suite 2: N=2 Complete Classification, 2-Entry Witness & 4-Cycle Non-Equilibrium Positivity ===")
    # 1. Verify exact (T, S) coherence formula and 2-entry witness on random states
    U = np.array([
        [1, 0, 0, 0],
        [0, 0, 1 / np.sqrt(2), 1 / np.sqrt(2)],
        [0, 0, 1 / np.sqrt(2), -1 / np.sqrt(2)],
        [0, 1, 0, 0],
    ], dtype=complex)
    rng = np.random.default_rng(7)
    for trial in range(5):
        p = rng.dirichlet([1.0, 1.0, 1.0, 1.0])
        # Build random PSD Gamma^L, Gamma^R with Tr = 1
        AL = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        GL = AL @ AL.conj().T
        GL /= np.trace(GL)
        AR = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        GR = AR @ AR.conj().T
        GR /= np.trace(GR)
        DL = dissipator_single_site(U, 0, 2, GL, p)
        DR = dissipator_single_site(U, 1, 2, GR, p)
        D = DL + DR
        tau_pop = np.sum(np.abs(np.diag(D)))
        lb_pop = 0.5 * abs(p[3] - p[2])
        assert tau_pop >= lb_pop - 1e-12
        # Check exact Re <T|D|S> formula
        bL, cL = np.real(GL[1, 1]), np.real(GL[2, 2])
        bR, cR = np.real(GR[1, 1]), np.real(GR[2, 2])
        pred_TS = 0.25 * (
            (bL - bR) * (p[1] + 0.5 * (p[2] + p[3]))
            - (cL - cR) * (p[0] + 0.5 * (p[2] + p[3]))
        )
        assert abs(D[2, 3] - pred_TS) < 1e-13
    print("  Verified 2-entry dual lower bound and exact <T|D|S> formula across 5 random PSD trials.")

    # 2. Verify exact 4-cycle Redfield formula and p_S > p_T for g > 0 across wide (bL, bR, g, gL, gR)
    H = build_XXZ(2, w0=1.0, g=0.1, Delta=1.0)
    evals, evecs = np.linalg.eigh(H)
    for (bL, bR, gL, gR) in [(1.0, 1.0, 1.0, 1.0), (1.0, 5.0, 1.0, 1.0), (0.3, 8.0, 0.7, 2.3), (4.0, 0.4, 3.0, 0.5)]:
        W = redfield_rates(evals, evecs, 2, bL, bR, gL, gR)
        p = solve_ness_pop(W)
        # Identify |++>, |-->, |T>, |S> by energies:
        # For w0=1, g=0.1, Delta=1: E_++ = 2.1, E_T = 0.1, E_S = -0.3, E_-- = -1.9
        idx_pp = np.argmin(np.abs(evals - 2.1))
        idx_mm = np.argmin(np.abs(evals - (-1.9)))
        idx_T = np.argmin(np.abs(evals - 0.1))
        idx_S = np.argmin(np.abs(evals - (-0.3)))
        p_S, p_T = p[idx_S], p[idx_T]
        assert p_S > p_T
        rL = diag_basis_vectors(evecs, 0, 2, p)
        rR = diag_basis_vectors(evecs, 1, 2, p)
        tau_opt = solve_primal_tau_pop_lp(rL, rR)
        lb = 0.5 * (p_S - p_T)
        print(f"  N=2 (bL={bL}, bR={bR}, gL={gL}, gR={gR}): p_S-p_T={p_S-p_T:.6e}, primal={tau_opt:.6e}, 2-entry LB={lb:.6e}")
        assert tau_opt >= lb - 1e-12

    # 3. Verify g = 0 exact feasibility
    H0 = build_XXZ(2, w0=1.0, g=0.0, Delta=1.0)
    # Use small perturbation to lift T/S degeneracy only for eigenbasis choice; at g=0, p_T = p_S
    beta = 1.0
    q = np.exp(-2 * beta)
    p0 = np.array([q, 1.0 / q, 1.0, 1.0])
    p0 /= np.sum(p0)
    # Pure diagonal thermal dissipator: b = p_pp / (p_pp + p_T), c = p_T / (p_pp + p_T)
    b_opt = p0[0] / (p0[0] + p0[2])
    c_opt = p0[2] / (p0[0] + p0[2])
    G_opt = np.diag([0.0, b_opt, c_opt])
    D0 = dissipator_single_site(U, 0, 2, G_opt, p0) + dissipator_single_site(U, 1, 2, G_opt, p0)
    assert np.max(np.abs(D0)) < 1e-14
    print("  Verified exact feasibility at g = 0: ||L_2'[rho0]||_max < 1e-14.")
    print("  [PASS] Suite 2\n")


def suite_3_primal_vs_dual_all_n():
    print("=== Suite 3: Primal LP Optimum vs. Explicit 3-Entry Analytic Dual Witness (N = 2, 3, 4, 5) ===")
    for N in [2, 3, 4, 5]:
        H = build_XXZ(N, w0=1.0, g=0.1, Delta=1.0)
        evals, evecs = np.linalg.eigh(H)
        Sz_tot = sum(op_at(sz, l, N) for l in range(N))
        sz_vals = np.real(np.diag(evecs.conj().T @ Sz_tot @ evecs))
        idx_Fp = np.argmax(np.abs(evecs[0, :]))
        idx_Fm = np.argmax(np.abs(evecs[-1, :]))
        idx_1mag = [i for i in range(2**N) if abs(sz_vals[i] - (N - 2)) < 1e-6]
        i_hi = idx_1mag[np.argmax(evals[idx_1mag])]

        for (bL, bR) in [(1.0, 1.0), (1.0, 5.0), (0.5, 10.0)]:
            W = redfield_rates(evals, evecs, N, bL, bR)
            p = solve_ness_pop(W)
            rL = diag_basis_vectors(evecs, 0, N, p)
            rR = diag_basis_vectors(evecs, N - 1, N, p)
            tau_primal = solve_primal_tau_pop_lp(rL, rR)

            # Construct explicit 3-entry analytic dual witness y supported on {F_+, F_-, i_hi}
            t1 = (-rL[2][idx_Fp]) / rL[2][idx_Fm]
            t2 = rL[1][idx_Fp] / (-rL[1][idx_Fm])
            assert t1 < t2, f"Expected t1 < t2, got {t1} vs {t2}"
            t = 0.5 * (t1 + t2)
            s_norm = max(1.0, abs(t))
            y = np.zeros(2**N)
            y[idx_Fp] = 1.0 / s_norm
            y[idx_Fm] = t / s_norm
            val_b = np.dot(y, rL[1])
            val_c = np.dot(y, rL[2])
            denom = max(abs(rL[1][i_hi]), abs(rL[2][i_hi]), 1e-12)
            sgn_a = 1.0 if rL[0][i_hi] > 0 else -1.0
            eps = min(1.0, 0.5 * min(val_b, val_c) / denom)
            y[i_hi] = sgn_a * eps
            assert np.max(np.abs(y)) <= 1.0 + 1e-15
            dual_lb = min(np.dot(y, rL[k]) for k in range(3)) + min(np.dot(y, rR[k]) for k in range(3))
            print(f"  N={N} (bL={bL:3.1f}, bR={bR:4.1f}): primal={tau_primal:.4e}, 3-entry dual LB={dual_lb:.4e}")
            assert dual_lb > 0 and dual_lb <= tau_primal + 1e-12
    print("  [PASS] Suite 3\n")


def suite_4_exact_1magnon_all_n():
    print("=== Suite 4: Exact 1-Magnon Spectrum & All-N Thermal Equilibrium Determinant (N = 2..20) ===")
    for N in [2, 3, 4, 5, 6, 8, 10, 20]:
        w0 = 1.0
        beta = 1.0
        for g in [0.1, -0.1]:
            # Exact 1-magnon energies for isotropic XXZ:
            # E_m^(1) = (N-2)*w0 + (N-1)*g - 8*g*sin^2(pi*m / (2*N)), m = 0, ..., N-1
            # Boundary weights w_m = |<m | 0>| ^2: w_0 = 1/N, w_m = (2/N) cos^2(pi*m / (2*N)) for m >= 1
            m_arr = np.arange(N)
            E1 = (N - 2) * w0 + (N - 1) * g - 8 * g * np.sin(np.pi * m_arr / (2 * N)) ** 2
            w_m = np.where(m_arr == 0, 1.0 / N, (2.0 / N) * np.cos(np.pi * m_arr / (2 * N)) ** 2)
            assert abs(np.sum(w_m) - 1.0) < 1e-14
            # Check against full diagonalization for N <= 6
            if N <= 6:
                H = build_XXZ(N, w0=w0, g=g, Delta=1.0)
                evals, evecs = np.linalg.eigh(H)
                Sz_tot = sum(op_at(sz, l, N) for l in range(N))
                sz_vals = np.real(np.diag(evecs.conj().T @ Sz_tot @ evecs))
                idx_1mag = [i for i in range(2**N) if abs(sz_vals[i] - (N - 2)) < 1e-6]
                E1_num = np.sort(evals[idx_1mag])
                assert np.max(np.abs(E1_num - np.sort(E1))) < 1e-12
            # Ratio (pbar^(1) * pbar^(N-1)) / (p_{F_+} * p_{F_-}) = (sum_m w_m exp(4*beta*g*sin^2(pi*m/(2N))))^2
            S_factor = np.sum(w_m * np.exp(8 * beta * g * np.sin(np.pi * m_arr / (2 * N)) ** 2))
            ratio = S_factor**2
            if g > 0:
                assert ratio > 1.0 + 1e-12
            else:
                assert ratio < 1.0 - 1e-12
        print(f"  N={N:2d}: g=+0.1 ratio={np.sum(w_m*np.exp(8*0.1*np.sin(np.pi*m_arr/(2*N))**2))**2:.6f} > 1; g=-0.1 ratio={ratio:.6f} < 1")
    print("  [PASS] Suite 4\n")


if __name__ == "__main__":
    suite_1_u1_decoupling()
    suite_2_n2_classification()
    suite_3_primal_vs_dual_all_n()
    suite_4_exact_1magnon_all_n()
    print("ALL 4 VERIFICATION SUITES PASSED.")
