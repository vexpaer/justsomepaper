#!/usr/bin/env python3
"""
Reproducible numerical verification for Open Quantum Problem F12 counterexamples:
1. Minimal 6-dimensional counterexample: Omega_A = gbit, Omega_B = bit
2. Symmetric 36-dimensional non-classical counterexample: Omega_A = Omega_B = gbit otimes bit
"""

import numpy as np


def main():
    gbit_V = np.array([[1, 1, 1], [1, -1, 1], [1, -1, -1], [1, 1, -1]], dtype=float)
    R90 = np.array([[1, 0, 0], [0, 0, -1], [0, 1, 0]], dtype=float)
    assert np.allclose(np.linalg.matrix_power(R90, 4), np.eye(3))
    for k in range(4):
        assert np.allclose(R90 @ gbit_V[k], gbit_V[(k + 1) % 4])

    bit_V = np.eye(2, dtype=float)
    P0 = np.array([[1, 0], [0, 0]], dtype=float)
    P1 = np.array([[0, 0], [0, 1]], dtype=float)

    # 1. Minimal 6D counterexample
    T1 = np.kron(np.eye(3), P0) + np.kron(R90, P1)
    assert np.allclose(np.linalg.matrix_power(T1, 4), np.eye(6))
    V1 = [np.kron(va, vb) for va in gbit_V for vb in bit_V]
    V1_set = {tuple(v.astype(int)) for v in V1}
    assert {tuple((T1 @ v).astype(int)) for v in V1} == V1_set

    psi_out1 = (T1 @ np.kron(gbit_V[0], np.array([0.5, 0.5]))).reshape(3, 2)
    rank1 = np.linalg.matrix_rank(psi_out1)
    det1 = np.linalg.det(psi_out1[:2, :2])
    print(f"Counterexample 1 (6D gbit x bit): rank={rank1}, top-left 2x2 det={det1:.4f}")
    assert rank1 == 2 and abs(det1 + 0.5) < 1e-12

    # 2. Symmetric 36D non-classical counterexample
    V_sym = np.array(V1)
    assert np.linalg.matrix_rank(V_sym) == 6 < 8  # non-simplex (non-classical)
    T2 = (
        np.kron(np.kron(np.eye(3), P0), np.eye(6))
        + np.kron(np.kron(np.eye(3), P1), np.kron(R90, np.eye(2)))
    )
    assert np.allclose(np.linalg.matrix_power(T2, 4), np.eye(36))
    V2 = [np.kron(va, vb) for va in V_sym for vb in V_sym]
    V2_set = {tuple(v.astype(int)) for v in V2}
    assert {tuple((T2 @ v).astype(int)) for v in V2} == V2_set

    # Verify T2 also preserves all extremal product effects (hence preserves max tensor product)
    gbit_E = np.array([[0.5, 0.5, 0], [0.5, -0.5, 0], [0.5, 0, 0.5], [0.5, 0, -0.5]], dtype=float)
    bit_E = np.eye(2, dtype=float)
    sym_E = np.array([np.kron(eg, eb) for eg in gbit_E for eb in bit_E])
    for ea in sym_E:
        for eb in sym_E:
            e_back = T2.T @ np.kron(ea, eb)
            vals = [float(np.dot(e_back, v)) for v in V2]
            assert min(vals) >= -1e-12 and max(vals) <= 1.0 + 1e-12

    sA = np.kron(gbit_V[0], np.array([0.5, 0.5]))
    sB = np.kron(gbit_V[0], np.array([1.0, 0.0]))
    out2 = (T2 @ np.kron(sA, sB)).reshape(6, 6)
    rank2 = np.linalg.matrix_rank(out2)
    minor2 = np.linalg.det(out2[np.ix_([0, 1], [0, 2])])
    print(f"Counterexample 2 (36D symmetric non-classical): rank={rank2}, 2x2 minor={minor2:.4f}")
    assert rank2 == 2 and abs(minor2 + 0.5) < 1e-12
    print("ALL F12 VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
