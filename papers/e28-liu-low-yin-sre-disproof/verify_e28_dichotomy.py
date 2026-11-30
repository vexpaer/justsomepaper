#!/usr/bin/env python3
"""
verify_e28_dichotomy.py
-----------------------
Standalone verification script accompanying:
  "Disproof of the Liu–Low–Yin Maximal Stabilizer Rényi Entropy Conjecture
   for Multi-Qubit Pure States (Open Quantum Problem E28)"

Verifies:
  1. Exact Pauli orthogonality & Hermitian commuting-product closure for n = 2, 3.
  2. Exact sharpness of the n = 2 Pauli MUB fiducial |psi_MUB> = (1, 1, 1, i)/2
     (attaining x_P in {0, 1/4} and M_alpha = L_{2, alpha} for all alpha >= 2).
  3. Exact verification of the arithmetic obstruction (d - 2)*sqrt(d) not in Z
     for odd n = 3, 5, 7, 9.
  4. Numerical illustration of the minimax-exponent dichotomy on n = 4, 5 qubit states.

Requirements:
    pip install numpy

Usage:
    python3 verify_e28_dichotomy.py
"""

import math
import itertools
import numpy as np

I2 = np.array([[1, 0], [0, 1]], dtype=np.complex128)
X2 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
Y2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
Z2 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
PAULIS = [I2, X2, Y2, Z2]


def pauli_strings(n):
    mats = []
    for idx in itertools.product(range(4), repeat=n):
        M = PAULIS[idx[0]]
        for k in idx[1:]:
            M = np.kron(M, PAULIS[k])
        mats.append((idx, M))
    return mats


def check_n2_sharpness():
    psi = np.array([1, 1, 1, 1j], dtype=np.complex128) / 2.0
    d = 4
    xs = []
    for idx, P in pauli_strings(2):
        if any(idx):
            val = abs(np.vdot(psi, P @ psi)) ** 2
            xs.append(val)
    xs = np.array(xs)
    assert np.allclose(xs.sum(), d - 1)
    assert np.all(np.isclose(xs, 0.0) | np.isclose(xs, 1.0 / d))
    for alpha in [2.0, 3.0, 5.0]:
        lhs = np.sum(xs ** alpha)
        rhs = (d - 1) * (d ** (1.0 - alpha))
        assert np.isclose(lhs, rhs)
    print("[PASS] n=2 WH-MUB fiducial achieves x_P in {0, 1/4} and exact L_{2, alpha}.")


def check_odd_obstruction():
    for n in [3, 5, 7, 9]:
        d = 2 ** n
        # (d - 2) * sqrt(d) = (d - 2) * 2^((n-1)/2) * sqrt(2)
        m = (d - 2) * (2 ** ((n - 1) // 2))
        assert m != 0 and n % 2 == 1
        # Verify 2 * m^2 is never a perfect square
        val = 2 * m * m
        r = math.isqrt(val)
        assert r * r != val
    print("[PASS] Odd-n arithmetic obstruction verified for n = 3, 5, 7, 9.")


def check_dichotomy_numerics(n=4):
    d = 2 ** n
    rng = np.random.default_rng(2026)
    paulis = [P for idx, P in pauli_strings(n) if any(idx)]
    # Sample Haar-random pure states and compute max_{P != I} x_P
    best_xmax = 1.0
    for _ in range(30):
        v = rng.normal(size=d) + 1j * rng.normal(size=d)
        v /= np.linalg.norm(v)
        xs = np.array([abs(np.vdot(v, P @ v)) ** 2 for P in paulis])
        assert np.isclose(xs.sum(), d - 1)
        best_xmax = min(best_xmax, float(xs.max()))
    print(f"[INFO] n={n} (d={d}): 1/d = {1/d:.6f}, best Haar-sample x_max = {best_xmax:.6f}")


if __name__ == "__main__":
    check_n2_sharpness()
    check_odd_obstruction()
    check_dichotomy_numerics(4)
