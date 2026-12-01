#!/usr/bin/env python3
"""
verify_m14_43.py
----------------
Independent symbolic and numerical verification for:
  "The (4, 3) and (3, 4) Refined Bessis–Moussa–Villani Lower Bounds
   in All Finite Dimensions (Open Quantum Problem M14)"

Verified locally (Python 3.11.2, numpy, scipy, sympy):
  [PASS] Exact symbolic identity D4(u,v,w) == sum_{cyc} (v-u)(w-u) G_u(v,w) verified.
  [PASS] Matrix quadratic-form & exponential bounds verified for d in [2,3,4,5,6,8,12] (max rel err = 2.12e-14).
"""

import itertools
import numpy as np
from scipy.linalg import expm
import sympy as sp


def verify_symbolic_identity():
    u, v, w = sp.symbols("u v w", positive=True)
    h4 = sum(
        (u ** 3) ** a * (v ** 3) ** b * (w ** 3) ** (4 - a - b)
        for a in range(5)
        for b in range(5 - a)
    )
    D4 = sp.expand(h4 - 15 * u ** 4 * v ** 4 * w ** 4)
    q1 = lambda x, y: x ** 5 + x ** 4 * y + x ** 3 * y ** 2 + 2 * x ** 2 * y ** 3 + 2 * x * y ** 4 + 2 * y ** 5
    q2 = lambda x, y: y ** 3 * (x ** 2 + x * y + y ** 2)
    q3 = lambda x, y: x ** 2 * y ** 3 * (x + 2 * y) / (x + y)
    q4 = lambda x, y: x ** 2 * y ** 4 / (x + y)
    G = lambda x, y, z: (
        q1(x, y) * q1(x, z)
        + q2(x, y) * q2(x, z)
        + 5 * q3(x, y) * q3(x, z)
        + 5 * q4(x, y) * q4(x, z)
        + 20 * x ** 3 * y ** 5 * z ** 5 / ((x + y) * (x + z) * (y + z))
    )
    cyc = sp.together(
        (v - u) * (w - u) * G(u, v, w)
        + (w - v) * (u - v) * G(v, w, u)
        + (u - w) * (v - w) * G(w, u, v)
    )
    diff = sp.simplify(cyc - D4)
    assert diff == 0, f"Symbolic check failed: {diff}"
    print("[PASS] Exact symbolic identity D4(u,v,w) == sum_{cyc} (v-u)(w-u) G_u(v,w) verified.")


def word_mean_43(A, B):
    d = A.shape[0]
    total = 0.0 + 0.0j
    count = 0
    for pos_B in itertools.combinations(range(7), 3):
        pos_B_set = set(pos_B)
        M = np.eye(d, dtype=np.complex128)
        for idx in range(7):
            M = M @ (B if idx in pos_B_set else A)
        total += np.trace(M)
        count += 1
    assert count == 35
    return float(np.real(total) / 35.0)


def G_matrix(u_i, u_vec):
    x = u_i
    y = u_vec
    q1 = x ** 5 + x ** 4 * y + x ** 3 * y ** 2 + 2 * x ** 2 * y ** 3 + 2 * x * y ** 4 + 2 * y ** 5
    q2 = y ** 3 * (x ** 2 + x * y + y ** 2)
    q3 = x ** 2 * y ** 3 * (x + 2 * y) / (x + y)
    q4 = x ** 2 * y ** 4 / (x + y)
    cauchy_scale = y ** 5 / (x + y)
    return (
        np.outer(q1, q1)
        + np.outer(q2, q2)
        + 5.0 * np.outer(q3, q3)
        + 5.0 * np.outer(q4, q4)
        + 20.0 * (x ** 3) * np.outer(cauchy_scale, cauchy_scale) / (y[:, None] + y[None, :])
    )


def verify_matrix_identities():
    rng = np.random.default_rng(20261130)
    max_rel_err = 0.0
    for d in [2, 3, 4, 5, 6, 8, 12]:
        for _ in range(5):
            H0 = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            K0 = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            H = (H0 + H0.conj().T) / (2.0 * np.sqrt(d))
            K = (K0 + K0.conj().T) / (2.0 * np.sqrt(d))
            A = expm(H)
            B = expm(K)

            a, U = np.linalg.eigh(A)
            u_vec = a ** (1.0 / 3.0)
            B_eig = U.conj().T @ B @ U

            lhs_mean = word_mean_43(A, B)
            A43 = (U * (u_vec ** 4)) @ U.conj().T
            rhs_tp = float(np.real(np.trace(np.linalg.matrix_power(A43 @ B, 3))))
            defect_direct = 15.0 * (lhs_mean - rhs_tp)

            defect_qf = 0.0
            for i in range(d):
                Gi = G_matrix(u_vec[i], u_vec)
                eigs_Gi = np.linalg.eigvalsh(Gi)
                assert eigs_Gi[0] >= -1e-10 * max(1.0, eigs_Gi[-1])
                vi = (u_vec - u_vec[i]) * B_eig[:, i]
                val_i = float(np.real(np.vdot(vi, (B_eig * Gi) @ vi)))
                assert val_i >= -1e-10 * max(1.0, defect_direct)
                defect_qf += 3.0 * val_i

            rel_err = abs(defect_direct - defect_qf) / max(1.0, abs(defect_direct))
            max_rel_err = max(max_rel_err, rel_err)
            assert rel_err < 1e-11

            rhs_exp43 = float(np.real(np.trace(expm(4.0 * H + 3.0 * K))))
            assert lhs_mean >= rhs_tp - 1e-11 and rhs_tp >= rhs_exp43 - 1e-11
            lhs_mean34 = word_mean_43(B, A)
            rhs_exp34 = float(np.real(np.trace(expm(3.0 * H + 4.0 * K))))
            assert lhs_mean34 >= rhs_exp34 - 1e-11

    print(f"[PASS] Matrix quadratic-form & exponential bounds verified for d in [2,3,4,5,6,8,12] (max rel err = {max_rel_err:.2e}).")


if __name__ == "__main__":
    verify_symbolic_identity()
    verify_matrix_identities()
