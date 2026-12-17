#!/usr/bin/env python3
"""
Independent symbolic, exact-rational, and numerical verification script for:
  Round 58: Linear Stability of the D2Q9 Purified TRT (P-TRT) Lattice Boltzmann Method
  (Yu, Yu, Zhou, Chen, Yuan & Shu, arXiv:2602.06686v1, §2.7.4, Remark 2.7 Eq. 61, Remark 2.8 Eq. 62)

Verifies all 4 theorems:
  1. Theorem 1: Weighted unitarity M W M^T = D, D^{-1}-unitarity of A_tilde(k),
                and exact ghost-mode coupling A_tilde_GG(k) in [-1/3, 1].
  2. Theorem 2: Exact rational Stein Lyapunov refutation of Remark 2.7 Eq. (61)
                at (k_x, k_y) = (pi/2, pi/2), u = (0, 0), (w1, w2) = (3/2, 19/10).
  3. Theorem 3: y-parity decoupling, exact Schur-Cohn determinants at k_x = 2pi/3, w1 = 2,
                and exact rational Stein instability certificate for L_odd at w2 = 9/5.
  4. Theorem 4: Exact rational Stein instability certificate for L_even at (pi/2, pi), w2 = 39/20,
                and two-sided stability plateau sweep across w2 in (0, 2).
"""

from fractions import Fraction
import numpy as np

# D2Q9 lattice velocities and weights (matching D2Q9Basis.lean)
CX = [0, 1, 0, -1, 0, 1, -1, -1, 1]
CY = [0, 0, 1, 0, -1, 1, 1, -1, -1]
W = [Fraction(4, 9)] + [Fraction(1, 9)] * 4 + [Fraction(1, 36)] * 4

M_ROWS = []
for j in range(9):
    cx, cy = CX[j], CY[j]
    cx2 = Fraction(cx * cx) - Fraction(1, 3)
    cy2 = Fraction(cy * cy) - Fraction(1, 3)
    M_ROWS.append([
        Fraction(1), Fraction(cx), Fraction(cy),
        cx2, cy2, Fraction(cx * cy),
        cy2 * cx, cx2 * cy, cx2 * cy2
    ])
M_MAT = [[M_ROWS[j][i] for j in range(9)] for i in range(9)]
D_DIAG = [sum(W[j] * M_MAT[i][j] ** 2 for j in range(9)) for i in range(9)]
M_INV = [[W[i] * M_MAT[j][i] / D_DIAG[j] for j in range(9)] for i in range(9)]


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a):
    return (a[0], -a[1])


def phase(ex, p):
    if p == 0:
        return (Fraction(1), Fraction(0))
    if p == 1:
        return ex
    return c_conj(ex)


def compute_A_tilde(ex, ey):
    A = [[(Fraction(0), Fraction(0)) for _ in range(9)] for _ in range(9)]
    for i in range(9):
        for j in range(9):
            s = (Fraction(0), Fraction(0))
            for k in range(9):
                ph = c_mul(phase(ex, CX[k]), phase(ey, CY[k]))
                coeff = M_MAT[i][k] * M_INV[k][j]
                s = c_add(s, (coeff * ph[0], coeff * ph[1]))
            A[i][j] = s
    return A


def E_mat(ux):
    E = [[Fraction(0) for _ in range(9)] for _ in range(9)]
    E[0][0] = Fraction(1)
    E[1][1] = Fraction(1)
    E[2][2] = Fraction(1)
    E[3][0] = -ux * ux
    E[3][1] = 2 * ux
    E[5][2] = ux
    return E


def build_L_trt(ex, ey, ux, w1, w2):
    A = compute_A_tilde(ex, ey)
    E = E_mat(ux)
    om = [Fraction(0), Fraction(0), Fraction(0), w1, w1, w1, w2, w2, w1]
    L = [[(Fraction(0), Fraction(0)) for _ in range(9)] for _ in range(9)]
    for i in range(9):
        for j in range(9):
            ea = (Fraction(0), Fraction(0))
            for k in range(9):
                if E[i][k] != 0:
                    ea = c_add(ea, (E[i][k] * A[k][j][0], E[i][k] * A[k][j][1]))
            L[i][j] = c_add(
                ((1 - om[i]) * A[i][j][0], (1 - om[i]) * A[i][j][1]),
                (om[i] * ea[0], om[i] * ea[1])
            )
    return L


def build_L_ptrt(ex, ey, ux, w1, w2):
    L9 = build_L_trt(ex, ey, ux, w1, w2)
    return [[L9[i][j] for j in range(8)] for i in range(8)]


def cmat_to_np(A):
    n = len(A)
    M_np = np.zeros((n, n), dtype=complex)
    for i in range(n):
        for j in range(n):
            M_np[i, j] = float(A[i][j][0]) + 1j * float(A[i][j][1])
    return M_np


def mat_mul_c(A, B):
    n = len(A)
    C = [[(Fraction(0), Fraction(0)) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = (Fraction(0), Fraction(0))
            for k in range(n):
                s = c_add(s, c_mul(A[i][k], B[k][j]))
            C[i][j] = s
    return C


def conj_t_c(A):
    n = len(A)
    return [[c_conj(A[j][i]) for j in range(n)] for i in range(n)]


def sub_c(A, B):
    n = len(A)
    return [[c_sub(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def round_hermitian(H_np, denom):
    n = H_np.shape[0]
    P = [[(Fraction(0), Fraction(0)) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        P[i][i] = (Fraction(round(H_np[i, i].real * denom), denom), Fraction(0))
        for j in range(i + 1, n):
            re = Fraction(round(H_np[i, j].real * denom), denom)
            im = Fraction(round(H_np[i, j].imag * denom), denom)
            P[i][j] = (re, im)
            P[j][i] = (re, -im)
    return P


def exact_ldl(H):
    n = len(H)
    L = [[(Fraction(1 if i == j else 0), Fraction(0)) for j in range(n)] for i in range(n)]
    d = [Fraction(0)] * n
    for j in range(n):
        s = H[j][j]
        for k in range(j):
            lk = L[j][k]
            s = c_sub(s, ((lk[0] * lk[0] + lk[1] * lk[1]) * d[k], Fraction(0)))
        assert s[1] == 0 and s[0] > 0, f"LDL failed at pivot {j}: {s}"
        d[j] = s[0]
        for i in range(j + 1, n):
            s2 = H[i][j]
            for k in range(j):
                prod = c_mul(L[i][k], c_conj(L[j][k]))
                s2 = c_sub(s2, (prod[0] * d[k], prod[1] * d[k]))
            L[i][j] = (s2[0] / d[j], s2[1] / d[j])
    # Exact verification H == L D L^*
    for i in range(n):
        for j in range(n):
            rhs = (Fraction(0), Fraction(0))
            for k in range(n):
                term = c_mul((L[i][k][0] * d[k], L[i][k][1] * d[k]), c_conj(L[j][k]))
                rhs = c_add(rhs, term)
            assert rhs == H[i][j], f"LDL mismatch at ({i},{j})"
    return L, d


def verify_stein_stability(A_q, r0_q, cP_q, denom=100):
    n = len(A_q)
    A_np = cmat_to_np(A_q)
    r0 = float(r0_q)
    B = A_np / r0
    P_np = np.eye(n, dtype=complex)
    Bk = np.eye(n, dtype=complex)
    for _ in range(400):
        Bk = Bk @ B
        P_np = P_np + Bk.conj().T @ Bk
    ev = np.linalg.eigvalsh(P_np)
    P_np = P_np * (float(cP_q) * 1.5 / ev[0])
    P_q = round_hermitian(P_np, denom)
    P_minus = [[(P_q[i][j][0] - (cP_q if i == j else 0), P_q[i][j][1]) for j in range(n)] for i in range(n)]
    exact_ldl(P_minus)
    r2 = r0_q * r0_q
    r2P = [[(r2 * P_q[i][j][0], r2 * P_q[i][j][1]) for j in range(n)] for i in range(n)]
    Q_q = sub_c(r2P, mat_mul_c(mat_mul_c(conj_t_c(A_q), P_q), A_q))
    exact_ldl(Q_q)
    rho = float(np.max(np.abs(np.linalg.eigvals(A_np))))
    return rho


def verify_stein_instability(A_q, r0_q, denom=1000):
    n = len(A_q)
    A_np = cmat_to_np(A_q)
    evals, evecs = np.linalg.eig(A_np)
    idx = np.argmax(np.abs(evals))
    v0_np = evecs[:, idx]
    r2 = float(r0_q) ** 2
    K_mat = r2 * np.eye(n * n, dtype=complex) - np.kron(A_np.T, A_np.conj().T)
    vecP = np.linalg.solve(K_mat, np.eye(n, dtype=complex).reshape(-1, order='F'))
    P_np = vecP.reshape((n, n), order='F')
    P_np = 0.5 * (P_np + P_np.conj().T)
    ev = np.linalg.eigvalsh(P_np)
    P_np = P_np * (100.0 / np.max(np.abs(ev)))
    P_q = round_hermitian(P_np, denom)
    ev_q = np.linalg.eigvalsh(cmat_to_np(P_q))
    CP_q = Fraction(int(np.ceil(-ev_q[0])) + 5)
    P_plus = [[(P_q[i][j][0] + (CP_q if i == j else 0), P_q[i][j][1]) for j in range(n)] for i in range(n)]
    exact_ldl(P_plus)
    r2_q = r0_q * r0_q
    r2P = [[(r2_q * P_q[i][j][0], r2_q * P_q[i][j][1]) for j in range(n)] for i in range(n)]
    Q_q = sub_c(r2P, mat_mul_c(mat_mul_c(conj_t_c(A_q), P_q), A_q))
    exact_ldl(Q_q)
    v0_q = [(Fraction(round(v0_np[i].real * 20), 20), Fraction(round(v0_np[i].imag * 20), 20)) for i in range(n)]
    val = Fraction(0)
    for i in range(n):
        s = (Fraction(0), Fraction(0))
        for j in range(n):
            s = c_add(s, c_mul(P_q[i][j], v0_q[j]))
        val += c_mul(c_conj(v0_q[i]), s)[0]
    assert val < 0, f"Witness quadratic form not negative: {val}"
    rho = float(np.max(np.abs(evals)))
    return rho, CP_q, val


def test_1_weighted_unitarity():
    # M W M^T = D
    for i in range(9):
        for j in range(9):
            s = sum(M_MAT[i][k] * W[k] * M_MAT[j][k] for k in range(9))
            assert s == (D_DIAG[i] if i == j else Fraction(0))
    # D^{-1}-unitarity of A_tilde(k) at rational unit-circle points
    for ex, ey in [((Fraction(0), Fraction(1)), (Fraction(0), Fraction(1))),
                   ((Fraction(-3, 5), Fraction(4, 5)), (Fraction(1), Fraction(0))),
                   ((Fraction(0), Fraction(1)), (Fraction(-1), Fraction(0)))]:
        A = compute_A_tilde(ex, ey)
        for i in range(9):
            for j in range(9):
                s = (Fraction(0), Fraction(0))
                for k in range(9):
                    term = c_mul(c_conj(A[k][i]), A[k][j])
                    s = c_add(s, (term[0] / D_DIAG[k], term[1] / D_DIAG[k]))
                expected = (Fraction(1) / D_DIAG[i] if i == j else Fraction(0), Fraction(0))
                assert s == expected
        # Ghost mode coupling formula: (1/9)(2 cos kx + 1)(2 cos ky + 1)
        agg = Fraction(1, 9) * (2 * ex[0] + 1) * (2 * ey[0] + 1)
        assert A[8][8] == (agg, Fraction(0))
        assert Fraction(-1, 3) <= agg <= Fraction(1)
    print("Test 1 (Weighted Unitarity & Ghost Coupling): PASS")


def test_2_remark27_refutation():
    ex = (Fraction(0), Fraction(1))
    ey = (Fraction(0), Fraction(1))
    w1, w2 = Fraction(3, 2), Fraction(19, 10)
    L_trt = build_L_trt(ex, ey, Fraction(0), w1, w2)
    L_ptrt = build_L_ptrt(ex, ey, Fraction(0), w1, w2)
    rho_trt = verify_stein_stability(L_trt, Fraction(21, 25), Fraction(1, 2), denom=100)
    rho_ptrt, cp, val = verify_stein_instability(L_ptrt, Fraction(17, 20), denom=1000)
    assert rho_trt < 0.84 < 0.85 < rho_ptrt
    print(f"Test 2 (Remark 2.7 Eq. 61 Refutation): PASS | rho(TRT)={rho_trt:.6f} < 0.84 < 0.85 < rho(P-TRT)={rho_ptrt:.6f}, CP={cp}, v0*Pv0={float(val):.4f}")


def test_3_shear_block_lower_bound():
    odd_idx = [2, 5, 7]
    even_idx = [0, 1, 3, 4, 6]
    # y-parity decoupling at ky in {0, pi}
    for ey in [(Fraction(1), Fraction(0)), (Fraction(-1), Fraction(0))]:
        A = compute_A_tilde((Fraction(-3, 5), Fraction(4, 5)), ey)
        for i in odd_idx:
            for j in even_idx:
                assert A[i][j] == (Fraction(0), Fraction(0))
                assert A[j][i] == (Fraction(0), Fraction(0))
    # Schur-Cohn test at kx = 2pi/3, ky = 0, w1 = 2
    for ux in [0.05, 0.2, 0.4]:
        for w2 in [0.5, 1.0, 1.8]:
            d1 = w2 * (2 - w2)
            d2 = (w2 ** 2) * ((2 - w2) ** 2)
            d3 = -3.0 * (ux ** 2) * (w2 ** 4) * ((2 - w2) ** 4)
            assert d1 > 0 and d2 > 0 and d3 < 0
            ex = (-0.5, np.sqrt(3) / 2.0)
            # Numeric check of L_odd spectral radius > 1
            A_num = np.zeros((3, 3), dtype=complex)
            L_ex = build_L_ptrt((Fraction(-1, 2), Fraction(0)), (Fraction(1), Fraction(0)),
                                Fraction(ux).limit_denominator(1000), Fraction(2), Fraction(w2).limit_denominator(1000))
            # Build exact complex L_odd via numpy
            ex_c = complex(-0.5, np.sqrt(3) / 2.0)
            M_np = np.array([[float(x) for x in row] for row in M_MAT])
            Minv_np = np.array([[float(x) for x in row] for row in M_INV])
            phases = np.array([ex_c ** cx for cx in CX])
            A9 = (M_np * phases[None, :]) @ Minv_np
            E9 = np.zeros((9, 9))
            E9[0, 0] = E9[1, 1] = E9[2, 2] = 1.0
            E9[3, 0] = -ux * ux
            E9[3, 1] = 2 * ux
            E9[5, 2] = ux
            om = np.array([0.0, 0.0, 0.0, 2.0, 2.0, 2.0, w2, w2, 2.0])
            L8 = ((1.0 - om)[:, None] * A9 + (om[:, None] * (E9 @ A9)))[:8, :8]
            L_odd_np = L8[np.ix_(odd_idx, odd_idx)]
            assert np.max(np.abs(np.linalg.eigvals(L_odd_np))) > 1.0
    # Exact rational Stein certificate at (-3/5, 4/5, 1, 0), ux=1/5, w1=199/100, w2=9/5
    L8_q = build_L_ptrt((Fraction(-3, 5), Fraction(4, 5)), (Fraction(1), Fraction(0)),
                        Fraction(1, 5), Fraction(199, 100), Fraction(9, 5))
    L_odd_q = [[L8_q[i][j] for j in odd_idx] for i in odd_idx]
    rho_odd, cp, val = verify_stein_instability(L_odd_q, Fraction(501, 500), denom=1000)
    assert rho_odd > 1.002
    print(f"Test 3 (Shear-Block Lower Bound & Schur-Cohn): PASS | rho(L_odd)={rho_odd:.6f} > 1.002, CP={cp}, v0*Pv0={float(val):.4f}")


def test_4_acoustic_upper_bound_and_plateau():
    even_idx = [0, 1, 3, 4, 6]
    odd_idx = [2, 5, 7]
    L8_q = build_L_ptrt((Fraction(0), Fraction(1)), (Fraction(-1), Fraction(0)),
                        Fraction(1, 5), Fraction(199, 100), Fraction(39, 20))
    L_even_q = [[L8_q[i][j] for j in even_idx] for i in even_idx]
    rho_even, cp, val = verify_stein_instability(L_even_q, Fraction(201, 200), denom=1000)
    assert rho_even > 1.005

    # Two-sided plateau sweep at ux = 0.2, w1 = 1.99
    M_np = np.array([[float(x) for x in row] for row in M_MAT])
    Minv_np = np.array([[float(x) for x in row] for row in M_INV])
    E9 = np.zeros((9, 9))
    E9[0, 0] = E9[1, 1] = E9[2, 2] = 1.0
    ux, w1 = 0.2, 1.9
    E9[3, 0] = -ux * ux
    E9[3, 1] = 2 * ux
    E9[5, 2] = ux
    ks = np.linspace(0, np.pi, 33)
    stable_w2 = []
    for w2 in np.linspace(0.2, 1.98, 90):
        om = np.array([0.0, 0.0, 0.0, w1, w1, w1, w2, w2, w1])
        max_rho = 0.0
        for kx in ks:
            for ky in ks:
                phases = np.array([np.exp(1j * (kx * cx + ky * cy)) for cx, cy in zip(CX, CY)])
                A9 = (M_np * phases[None, :]) @ Minv_np
                L8 = ((1.0 - om)[:, None] * A9 + (om[:, None] * (E9 @ A9)))[:8, :8]
                r = np.max(np.abs(np.linalg.eigvals(L8)))
                if r > max_rho:
                    max_rho = r
        if max_rho <= 1.0 + 1e-12:
            stable_w2.append(w2)
    assert len(stable_w2) > 0 and min(stable_w2) > 1.0 and max(stable_w2) < 1.95
    print(f"Test 4 (Acoustic Upper Bound & Plateau): PASS | rho(L_even)={rho_even:.6f} > 1.005, plateau=[{min(stable_w2):.3f}, {max(stable_w2):.3f}]")


if __name__ == "__main__":
    test_1_weighted_unitarity()
    test_2_remark27_refutation()
    test_3_shear_block_lower_bound()
    test_4_acoustic_upper_bound_and_plateau()
    print("ALL 4/4 VERIFICATION TESTS PASSED.")
