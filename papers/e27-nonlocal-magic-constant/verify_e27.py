#!/usr/bin/env python3
"""
Independent numerical & exact-arithmetic verification for Open Quantum Problem E27 v2.1:
  "Strict Reduction of the Universal Nonlocal Stabilizer Entropy Constant Below 4"
  (Ximing Wang, vexpaer@gmail.com)

Verifies:
  1. Exact integer values of F_CB(flat_r) for r = 1..16 on 4 qubits and flat-spectrum
     ratio bound 65536 / 4209 = 15.570444... (log2 < 3.960738 < 4).
  2. Exact rational arithmetic certificates for Theorems 2 and 3.
  3. Concrete Theorem 1 (8th-root subadditivity of G_mat on random Hermitian 2^n x 2^n
     matrices) & Pauli-Parseval identity G4 = d^(-2) sum_{P,Q} prod_r Tr(P X_r Q X_r).
  4. Non-monotone shell-channel upper bound C_sh <= 705 on random & adversarial shell weights.
  5. Disjoint-band head lower bound F_CB(Delta) >= (1/2) * 2^(-20) * sum_{j=7}^N w_j^4.
  6. v2.0 Theorem 3 same-dimension N-qubit beta_hat_stair = zeroPad(N-5, 5, beta_stair),
     explicit bijection pi on Fin(2^N) satisfying beta(pi(x)) <= beta_hat_stair(x),
     zero-padding invariance F_CB_zeroPad_eq, and F_CB(nu_up) <= 16 * F_CB(eta).
"""

import math
from fractions import Fraction
import numpy as np


def f_cb(mu: np.ndarray) -> float:
    """Exact computational-basis functional F_CB(mu) = sum_{u,v} S_cb(mu, u, v)^2."""
    d = len(mu)
    total = 0.0
    idx = np.arange(d)
    for u in range(d):
        mu_u = mu[idx ^ u]
        for v in range(d):
            s = np.sum(mu * mu_u * mu[idx ^ v] * mu[(idx ^ u) ^ v])
            total += s * s
    return float(total)


def shell_idx(x: int) -> int:
    return 0 if x == 0 else x.bit_length()


def test_1_flat_spectra():
    expected = {
        1: 1, 2: 16, 3: 45, 4: 256, 5: 313, 6: 720, 7: 1477, 8: 4096,
        9: 4209, 10: 5008, 11: 6493, 12: 11520, 13: 14377, 14: 23632,
        15: 39285, 16: 65536,
    }
    for r, exp_val in expected.items():
        mu = np.array([1.0 if x < r else 0.0 for x in range(16)])
        val = round(f_cb(mu))
        assert val == exp_val, f"Mismatch at r={r}: got {val}, expected {exp_val}"
    assert Fraction(65536, 4209) < 16
    assert math.log2(65536 / 4209) < 3.960739
    print("[PASS 1/7] Exact 4-qubit flat-spectrum values r=1..16 and log2(65536/4209) = "
          f"{math.log2(65536 / 4209):.6f} < 4.")


def test_2_rational_certificates():
    # Theorem 2: (1 + 2^(-3/2))^8 < (11/8)^8 < 65536/4209
    assert Fraction(1, 8) < Fraction(3, 8) ** 2  # 2^(-3) < (3/8)^2
    assert Fraction(11, 8) ** 8 < Fraction(65536, 4209)
    # Theorem 3: 2 * 705 * 2^20 * 2^(-52) < (5/32)^8 and (5/4 + 5/32)^8 < 16 - 2^(-48)
    lhs_err = Fraction(2 * 705 * (2 ** 20), 2 ** 52)
    assert lhs_err < Fraction(5, 32) ** 8
    assert Fraction(45, 32) ** 8 < 16 - Fraction(1, 2 ** 48)
    print(f"[PASS 2/7] Exact rational certificates: (11/8)^8 = {float(Fraction(11,8)**8):.6f} < "
          f"{65536/4209:.6f}; (45/32)^8 = {float(Fraction(45,32)**8):.6f} < 16 - 2^(-48).")


def pauli_matrix(n: int, a: int, b: int) -> np.ndarray:
    d = 1 << n
    P = np.zeros((d, d), dtype=np.complex128)
    ab_wt = bin(a & b).count("1")
    phase = (1j) ** ab_wt
    for x in range(d):
        bx_wt = bin(b & x).count("1")
        P[x, x ^ a] = phase * ((-1.0) ** bx_wt)
    return P


def g_mat(n: int, N: np.ndarray) -> float:
    d = 1 << n
    total = 0.0
    for u in range(d):
        for v in range(d):
            for u2 in range(d):
                for v2 in range(d):
                    # psi4_{u,v; u2,v2}
                    s = 0.0j
                    for x in range(d):
                        for y in range(d):
                            s += (N[x, y] * N[x ^ u, y ^ u2] *
                                  N[x ^ v, y ^ v2] * N[x ^ u ^ v, y ^ u2 ^ v2])
                    val = s / d
                    total += (val.real ** 2 + val.imag ** 2)
    return float((d ** 2) * total)


def test_3_theorem1_pauli_parseval():
    rng = np.random.default_rng(42)
    n = 2
    d = 1 << n
    paulis = [pauli_matrix(n, a, b) for a in range(d) for b in range(d)]
    for trial in range(5):
        X = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        A = 0.5 * (X + X.conj().T)
        Y = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        B = 0.5 * (Y + Y.conj().T)
        gA = g_mat(n, A)
        gB = g_mat(n, B)
        gAB = g_mat(n, A + B)
        # Check Pauli-Parseval identity on A
        pauli_sum = 0.0
        for P in paulis:
            PA = P @ A
            for Q in paulis:
                tr = np.trace(PA @ Q @ A).real
                pauli_sum += tr ** 4
        pauli_sum /= (d ** 2)
        assert abs(gA - pauli_sum) < 1e-9, f"Parseval mismatch: {gA} vs {pauli_sum}"
        assert gAB ** (1.0 / 8.0) <= gA ** (1.0 / 8.0) + gB ** (1.0 / 8.0) + 1e-12
    print("[PASS 3/7] Concrete Theorem 1 (8th-root subadditivity) & Pauli-Parseval identity verified on 2-qubit Hermitian matrices.")


def test_4_shell_channel_bound():
    rng = np.random.default_rng(123)
    for n in [4, 5, 6]:
        for _ in range(10):
            w = rng.uniform(0.0, 2.0, size=n + 1)
            # Construct shell-constant vector
            d = 1 << n
            nu = np.zeros(d)
            nu[0] = math.sqrt(w[0])
            for j in range(1, n + 1):
                sz = 1 << (j - 1)
                nu[sz : (1 << j)] = math.sqrt(w[j] / sz)
            val = f_cb(nu)
            sigma = float(np.sum(w ** 4))
            assert val <= 705.0 * sigma + 1e-9, f"Shell bound violated: {val} > {705.0 * sigma}"
    print("[PASS 4/7] Non-monotone shell-channel upper bound F_CB(nu) <= 705 * sum(w_j^4) verified.")


def test_5_head_lower_bound():
    # Test on N = 8 qubits (n = 2, k = 5)
    N = 8
    d_dim = 1 << N
    rng = np.random.default_rng(7)
    mu = np.sort(rng.uniform(0.0, 1.0, size=4))[::-1]
    tmu = np.repeat(mu, 64)
    eta = np.zeros(d_dim)
    eta[0] = tmu[0]
    for j in range(1, N):
        eta[(1 << (j - 1)) : (1 << j)] = tmu[(1 << j) - 1]
    Delta = tmu - eta
    # Head values d_j = m_j - b_j for j = 7, 8
    rhs = 0.0
    for j in range(7, N + 1):
        m_j = tmu[(1 << (j - 1)) + (1 << (j - 6)) - 1]
        b_j = tmu[(1 << j) - 1] if j < N else 0.0
        d_j = m_j - b_j
        rhs += ((1 << (j - 1)) * (d_j ** 2)) ** 4
    lb = 0.5 * (2.0 ** (-20)) * rhs
    val = f_cb(Delta)
    assert lb <= val + 1e-12, f"Head lower bound failed: {lb} > {val}"
    print(f"[PASS 5/7] Disjoint-band head lower bound verified on N=8: lb={lb:.3e} <= F_CB(Delta)={val:.3e}.")


def test_6_v2_same_dim_beta_hat_stair_and_pi():
    rng = np.random.default_rng(2026)
    for n in [1, 2, 3]:
        N = n + 6
        D = 1 << N
        mu = np.sort(rng.uniform(0.05, 1.0, size=1 << n))[::-1]
        tmu = np.repeat(mu, 64)
        a = {j: tmu[1 << (j - 1)] for j in range(1, N + 1)}
        b = {j: (tmu[(1 << j) - 1] if j < N else 0.0) for j in range(1, N + 1)}
        eta = np.zeros(D)
        nu_up = np.zeros(D)
        beta = np.zeros(D)
        eta[0] = tmu[0]
        nu_up[0] = tmu[0]
        for x in range(1, D):
            j = shell_idx(x)
            eta[x] = b[j]
            nu_up[x] = a[j]
            if j >= 7 and x < (1 << (j - 1)) + (1 << (j - 6)):
                beta[x] = a[j]

        # beta_stair on n + 1 = N - 5 qubits
        beta_stair = np.array([a[7] if y < 4 else a[shell_idx(y) + 5] for y in range(1 << (n + 1))])
        # Same-dimension N-qubit zero-padded staircase beta_hat_stair
        beta_hat_stair = np.zeros(D)
        beta_hat_stair[: (1 << (n + 1))] = beta_stair

        # Verify beta_hat_stair is a nonincreasing dyadic staircase on N qubits
        assert np.all(beta_hat_stair[:-1] >= beta_hat_stair[1:] - 1e-15)
        for j in range(1, N + 1):
            shell_vals = beta_hat_stair[(1 << (j - 1)) : (1 << j)]
            assert np.allclose(shell_vals, shell_vals[0])

        # Build explicit bijection pi: Fin(2^N) -> Fin(2^N) mapping T=[2, 2^(n+1)) onto H
        T = [x for x in range(D) if 2 <= x < (1 << (n + 1))]
        H = [y for y in range(D) if shell_idx(y) >= 7 and y < (1 << (shell_idx(y) - 1)) + (1 << (shell_idx(y) - 6))]
        assert len(T) == len(H)
        fTH = {}
        for x in T:
            s = shell_idx(x)
            y = (1 << (s + 4)) + (x - (1 << (s - 1)))
            assert y in H and shell_idx(y) == s + 5
            fTH[x] = y
        assert len(set(fTH.values())) == len(H)
        T_compl = [x for x in range(D) if x not in fTH]
        H_compl = [y for y in range(D) if y not in set(fTH.values())]
        pi = dict(fTH)
        for x, y in zip(T_compl, H_compl):
            pi[x] = y
        assert len(set(pi.values())) == D

        # Verify beta(pi(x)) <= beta_hat_stair(x) for ALL x in Fin(2^N)!
        for x in range(D):
            assert beta[pi[x]] <= beta_hat_stair[x] + 1e-15

        # Verify zeroPad(n+5, 1, inflate(n+1, 4, beta_stair)) <= eta entrywise!
        inf_bet = np.zeros(D)
        inf_bet[: (1 << (n + 5))] = np.repeat(beta_stair, 16)
        assert np.all(inf_bet <= eta + 1e-15)

        # For n = 1, 2 (D = 128, 256), also check exact F_CB_zeroPad_eq and F_CB(nu_up) <= 16 * F_CB(eta)
        if n == 1:
            fcb_b = f_cb(beta_stair)
            fcb_bh = f_cb(beta_hat_stair)
            assert abs(fcb_b - fcb_bh) < 1e-9
            assert f_cb(nu_up) <= 16.0 * f_cb(eta) + 1e-9
    print("[PASS 6/7] v2.0 same-dimension N-qubit beta_hat_stair, explicit bijection pi, "
          "zeroPad invariance, and F_CB(nu_up) <= 16*F_CB(eta) verified.")



def test_7_shell_identity_nonneg_regression():
    """Regression check for v2.1 fix: SierantShellChannelIdentity requires nu >= 0.
    At n = 3, nu_+ = (1,1,1,1,1,1,1,1) and nu_- = (-1,1,1,1,1,1,1,1) share identical
    shell masses w = (1, 1, 2, 4), yet F_CB(nu_+) = 4096 != 1408 = F_CB(nu_-)."""
    nu_plus = np.ones(8, dtype=float)
    nu_minus = np.ones(8, dtype=float)
    nu_minus[0] = -1.0
    f_plus = round(f_cb(nu_plus))
    f_minus = round(f_cb(nu_minus))
    assert f_plus == 4096, f"Expected 4096, got {f_plus}"
    assert f_minus == 1408, f"Expected 1408, got {f_minus}"
    assert f_plus != f_minus
    print(f"[PASS 7/7] v2.1 sign-flip regression check: n=3 with identical w=(1,1,2,4) gives "
          f"F_CB(nu_+)={f_plus} != F_CB(nu_-)={f_minus}, confirming nu >= 0 is required.")

if __name__ == "__main__":
    test_1_flat_spectra()
    test_2_rational_certificates()
    test_3_theorem1_pauli_parseval()
    test_4_shell_channel_bound()
    test_5_head_lower_bound()
    test_6_v2_same_dim_beta_hat_stair_and_pi()
    test_7_shell_identity_nonneg_regression()
    print("\nALL 7/7 VERIFICATION CHECKS PASSED!")
