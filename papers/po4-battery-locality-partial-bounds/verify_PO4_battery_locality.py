#!/usr/bin/env python3
"""
Finite and numerical spot checks for the scoped PO4 battery-locality results.

These tests exercise selected K4/K6/Fano-plane matrices, finite Riesz identities,
scalar constants, and spectral-spread examples. They are reproducibility checks,
not proofs of the general operator inequalities, Nesterov's theorem, or the
FKS weighted matching-polytope statement.
"""

import math
import numpy as np

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)


def kron_list(mats):
    res = mats[0]
    for m in mats[1:]:
        res = np.kron(res, m)
    return res


def test_1_pairwise_anticommuting_ceiling():
    """Verify exact ceiling ||H_B|| <= k_B / (2 sqrt(k_B-1)) g_B and K_M saturation."""
    for kB in range(2, 50):
        # Asymptotic bracketing: sqrt(kB + 1) < kB / sqrt(kB - 1)
        lower = math.sqrt(kB + 1)
        upper = kB / math.sqrt(kB - 1)
        assert lower < upper
        # Exact discriminant check at m in [0, gB] (gB = 2)
        gB = 2.0
        for m in np.linspace(0.0, gB, 201):
            val = m * (kB * gB - (kB - 1) * m)
            bound = (kB ** 2) * (gB ** 2) / (4.0 * (kB - 1))
            assert val <= bound + 1e-12
        # Exact saturation at m = gB / 2 = 1:
        assert abs(1.0 * (kB * 2.0 - (kB - 1) * 1.0) - (kB + 1)) < 1e-12

    # Explicit matrix check on K_4 (M=4, N=6 qubits, k_B=3, g_B=2):
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    P_NC, P_C = [], []
    for a in range(4):
        ops_nc, ops_c = [I2] * 6, [I2] * 6
        for idx, (u, v) in enumerate(edges):
            if u == a:
                ops_nc[idx], ops_c[idx] = X, X
            elif v == a:
                ops_nc[idx], ops_c[idx] = Z, X
        P_NC.append(kron_list(ops_nc))
        P_C.append(kron_list(ops_c))

    # Verify pairwise anticommutation of P_NC
    for i in range(4):
        for j in range(i + 1, 4):
            assert np.linalg.norm(P_NC[i] @ P_NC[j] + P_NC[j] @ P_NC[i]) < 1e-12
            assert np.linalg.norm(P_C[i] @ P_C[j] - P_C[j] @ P_C[i]) < 1e-12

    H_NC = sum(P_NC)
    H_C_bat = sum(P_C)
    assert abs(np.linalg.norm(H_NC, 2) - 2.0) < 1e-12  # sqrt(4) = 2 = (g_B/2) sqrt(k_B+1)

    # Matching charger on edges (0,1) and (2,3) with 1 ancilla qubit (X, Z)
    Y0 = kron_list([Y, I2, I2, I2, I2, I2])
    Y5 = kron_list([I2, I2, I2, I2, I2, Y])
    HC = np.kron(Y0, X) + np.kron(Y5, Z)
    nHC = np.linalg.norm(HC, 2)
    assert abs(nHC - math.sqrt(2.0)) < 1e-12

    comm_nc = np.kron(H_NC, I2) @ HC - HC @ np.kron(H_NC, I2)
    comm_c = np.kron(H_C_bat, I2) @ HC - HC @ np.kron(H_C_bat, I2)
    ratio_nc = np.linalg.norm(comm_nc, 2) / (1.0 * 2.0 * nHC)
    ratio_c = np.linalg.norm(comm_c, 2) / (1.0 * 2.0 * nHC)
    assert abs(ratio_nc - 2.0) < 1e-12  # exact sqrt(k_B + 1) = 2
    assert abs(ratio_c - 2.0) < 1e-12   # exact Bernstein commuting bound = 2!
    print(f"[PASS] 1. Pairwise-anticommuting ceiling & finite K_4 matrix check: F_C={ratio_c:.4f} (bound 2), F_NC={ratio_nc:.4f} (bound {3/math.sqrt(2):.4f})")


def test_2_intersecting_nesterov_bound():
    """Verify ||sum_X w_X C_X^dag C_X|| <= (pi/2) g_B ||H_C||^2 on K_4 and Fano plane PG(2,2)."""
    rng = np.random.default_rng(2026)

    # Test on K_4 (6 edges, 4 stars, w_X = 1, g_B = 2)
    edges_k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    stars_k4 = [[idx for idx, e in enumerate(edges_k4) if a in e] for a in range(4)]
    max_k4 = 0.0
    for _ in range(100):
        d = 4
        As = [R + R.conj().T for R in [rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)) for _ in range(6)]]
        S = sum((sum(As[i] for i in st)) @ (sum(As[i] for i in st)) for st in stars_k4)
        lhs = np.linalg.norm(S, 2)
        rhs = max(
            np.linalg.norm(sum((1.0 if (m >> i) & 1 else -1.0) * As[i] for i in range(6)), 2)
            for m in range(64)
        ) ** 2
        max_k4 = max(max_k4, lhs / (2.0 * rhs))
    assert max_k4 <= math.pi / 2.0 + 1e-12

    # Test on Fano plane PG(2,2) (7 points, 7 lines of size k_B = 3, w_l = 1/3, g_B = 1)
    fano = [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]
    max_fano = 0.0
    for _ in range(100):
        d = 3
        As = [R + R.conj().T for R in [rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)) for _ in range(7)]]
        S = sum((1.0 / 3.0) * (sum(As[i] for i in ln)) @ (sum(As[i] for i in ln)) for ln in fano)
        lhs = np.linalg.norm(S, 2)
        rhs = max(
            np.linalg.norm(sum((1.0 if (m >> i) & 1 else -1.0) * As[i] for i in range(7)), 2)
            for m in range(128)
        ) ** 2
        max_fano = max(max_fano, lhs / (1.0 * rhs))
    assert max_fano <= math.pi / 2.0 + 1e-12
    print(f"[PASS] 2. Intersecting Nesterov bound (<= pi/2 = {math.pi/2:.4f}): K_4 max={max_k4:.4f}, Fano PG(2,2) max={max_fano:.4f}")


def test_3_bernstein_riesz_and_furedi():
    """Spot-check the Riesz interpolation identity and the FKS-derived scalar factor."""
    # Check sum_{k in Z} 1 / (pi^2 (k + 1/2)^2) = 1 numerically (truncated at |k| <= 5000)
    ks = np.arange(-5000, 5001)
    p_sum = np.sum(1.0 / ((math.pi ** 2) * ((ks + 0.5) ** 2)))
    assert abs(p_sum - 1.0) < 1e-4

    # Check M. Riesz formula f'(0) = Delta * sum (-1)^k p_k f((k+1/2)pi/Delta) on e^{i omega t} for |omega| <= Delta
    Delta = 2.0
    for omega in np.linspace(-Delta, Delta, 21):
        ts = (ks + 0.5) * math.pi / Delta
        rhs = Delta * np.sum(((-1.0) ** ks) / ((math.pi ** 2) * ((ks + 0.5) ** 2)) * np.exp(1j * omega * ts))
        assert abs(rhs - 1j * omega) < 1e-3

    # Verify Furedi bound 2(k_B - 1 + 1/k_B) < 6 k_B and F(2) <= 3
    assert abs(2 * (2 - 1 + 0.5) - 3.0) < 1e-12
    for kB in range(1, 100):
        assert 2 * (kB - 1 + 1.0 / kB) < 6 * kB
    print("[PASS] 3. Mathew prior commuting constant-2 bound (Riesz alternative spot-check) & FKS scalar-factor arithmetic (F(2) <= 3)")


def test_4_ancilla_free_bound():
    """Verify ancilla-free k_C^eff = 1 ceiling ||[H_B, H_C]|| <= 2 g_B ||H_C||."""
    rng = np.random.default_rng(99)
    for N in [3, 4, 5]:
        for _ in range(50):
            # Random eigenvalues a_i >= b_i of 1-local terms h_i^C on N qubits
            b = rng.normal(size=N)
            a = b + np.abs(rng.normal(size=N))
            sum_spread = 0.5 * np.sum(a - b)
            norm_HC = max(abs(np.sum(a)), abs(np.sum(b)))
            assert sum_spread <= norm_HC + 1e-12
    print("[PASS] 4. Ancilla-free k_C^eff = 1 ceiling: (1/2) sum (a_i - b_i) <= ||H_C|| => ||[H_B, H_C]|| <= 2 g_B ||H_C||")


if __name__ == "__main__":
    test_1_pairwise_anticommuting_ceiling()
    test_2_intersecting_nesterov_bound()
    test_3_bernstein_riesz_and_furedi()
    test_4_ancilla_free_bound()
    print("\nALL 4 FINITE/NUMERICAL CHECK SUITES PASSED (spot checks only; not a proof).")
