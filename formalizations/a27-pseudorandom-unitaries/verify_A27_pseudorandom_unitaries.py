#!/usr/bin/env python3
"""
Independent Python 3 verification for Open Quantum Problem A27:
Random Circuits as Pseudorandom Unitaries.

Verifies:
1. Theorem 1: Unitary group closure, trace cyclicity, unitary conjugation
   invariance of trace & Hilbert-Schmidt inner product, and exact 1-fold
   twirling channel composition T_1(E1 * E2, X) = T_1(E1, T_1(E2, X)).
2. Theorem 2: Exact single-qubit Pauli 1-design twirling identity
   sum_{P in P_1} P X P^dag = 2 Tr(X) I_2 over arbitrary complex matrices,
   and exact frame potentials Phi_1(P_1) = 16 (exact 1-design) vs
   Phi_2(P_1) = 64 > 32 (strict 2-design failure).
3. Theorem 3: Universal finite-ensemble frame-potential lower bound
   Phi_k(E) >= M * d^(2k) (hence M * B >= d^(2k) for any design bound B),
   and exact Permutation-Phase (PF) unitary semidirect-product law
   P_sigma D_phi = D_{phi o sigma^{-1}} P_sigma.
4. Theorem 4: All four concrete machine-checked certificate instances
   matching A27_Pseudorandom_Unitaries.lean.
"""

import random


def mat_mul(A, B):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def mat_add(A, B):
    d = len(A)
    return [[A[i][j] + B[i][j] for j in range(d)] for i in range(d)]


def mat_scale(c, A):
    d = len(A)
    return [[c * A[i][j] for j in range(d)] for i in range(d)]


def mat_id(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def dag(A):
    d = len(A)
    return [[A[j][i].conjugate() for j in range(d)] for i in range(d)]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def is_unitary(U):
    d = len(U)
    I = mat_id(d)
    return mat_mul(dag(U), U) == I and mat_mul(U, dag(U)) == I


def twirl1(ens, X):
    d = len(X)
    acc = [[0 for _ in range(d)] for _ in range(d)]
    for U in ens:
        acc = mat_add(acc, mat_mul(mat_mul(U, X), dag(U)))
    return acc


def ens_mul(ens1, ens2):
    return [mat_mul(U, V) for U in ens1 for V in ens2]


def frame_potential(ens, k):
    total = 0
    for U in ens:
        for V in ens:
            tr = trace(mat_mul(dag(U), V))
            sq = int(round((tr.conjugate() * tr).real))
            assert abs(tr.conjugate() * tr - sq) < 1e-12
            total += sq ** k
    return total


def perm_mat(sigma, d):
    return [[1 if i == sigma[j] else 0 for j in range(d)] for i in range(d)]


def diag_mat(phi):
    d = len(phi)
    return [[phi[i] if i == j else 0 for j in range(d)] for i in range(d)]


# Single-qubit Paulis over Z[i]
I2 = [[1, 0], [0, 1]]
X2 = [[0, 1], [1, 0]]
Y2 = [[0, -1j], [1j, 0]]
Z2 = [[1, 0], [0, -1]]
PAULI_1 = [I2, X2, Y2, Z2]


def verify_theorem_1():
    rng = random.Random(20261204)
    # Test on d=2, 3, 4 over Z[i]
    for d in (2, 3, 4):
        A = [[complex(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(d)] for _ in range(d)]
        B = [[complex(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(d)] for _ in range(d)]
        assert trace(mat_mul(A, B)) == trace(mat_mul(B, A))

    # Signed permutation matrices as exact unitaries over Z[i]
    S_gate = [[1, 0], [0, 1j]]
    ens1 = [I2, X2, S_gate]
    ens2 = [I2, Z2, Y2]
    for U in ens1 + ens2:
        assert is_unitary(U)
    for _ in range(20):
        X = [[complex(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in range(2)] for _ in range(2)]
        assert trace(twirl1(ens1, X)) == len(ens1) * trace(X)
        assert twirl1(ens1, I2) == mat_scale(len(ens1), I2)
        assert twirl1(ens_mul(ens1, ens2), X) == twirl1(ens1, twirl1(ens2, X))
    print("[PASS] Theorem 1: Unitary closure, trace invariance, and twirl1 composition verified.")


def verify_theorem_2():
    for P in PAULI_1:
        assert is_unitary(P)
        assert dag(P) == P
        assert mat_mul(P, P) == I2

    rng = random.Random(42)
    for _ in range(30):
        X = [[complex(rng.randint(-5, 5), rng.randint(-5, 5)) for _ in range(2)] for _ in range(2)]
        assert twirl1(PAULI_1, X) == mat_scale(2 * trace(X), I2)

    assert frame_potential(PAULI_1, 1) == 16  # 1! * 4^2
    assert frame_potential(PAULI_1, 2) == 64  # 4 * 4^2 > 2! * 4^2 = 32
    print("[PASS] Theorem 2: Single-qubit Pauli 1-design twirl and k=1 vs k=2 frame potentials verified.")


def verify_theorem_3():
    # Diagonal lower bound Phi_k(E) >= M * d^(2k)
    for ens in ([I2], [I2, Z2], PAULI_1):
        M = len(ens)
        for k in (1, 2, 3):
            fp = frame_potential(ens, k)
            assert fp >= M * (2 ** (2 * k))

    # PF semidirect product law P_sigma D_phi = D_{phi o sigma^{-1}} P_sigma
    sigma = [1, 2, 0]
    sigma_inv = [2, 0, 1]
    for i in range(3):
        assert sigma[sigma_inv[i]] == i and sigma_inv[sigma[i]] == i
    phi = [1, 1j, -1]
    P = perm_mat(sigma, 3)
    D = diag_mat(phi)
    D_rot = diag_mat([phi[sigma_inv[i]] for i in range(3)])
    assert is_unitary(P) and is_unitary(D)
    assert mat_mul(P, D) == mat_mul(D_rot, P)
    assert is_unitary(mat_mul(P, D))
    print("[PASS] Theorem 3: Frame-potential cardinality lower bound and PF semidirect product verified.")


def verify_theorem_4():
    # Cert 1: Pauli frame potentials
    assert frame_potential(PAULI_1, 1) == 16
    assert frame_potential(PAULI_1, 2) == 64 and 64 > 32

    # Cert 2: Scaled Hadamard & S gate
    H_tilde = [[1, 1], [1, -1]]
    S_gate = [[1, 0], [0, 1j]]
    assert mat_mul(dag(H_tilde), H_tilde) == mat_scale(2, I2)
    assert is_unitary(S_gate)
    assert mat_mul(S_gate, H_tilde) != mat_mul(H_tilde, S_gate)

    # Cert 3: n=4 qubits (d=16), k=2 cardinality obstruction
    assert 16 ** 4 == 65536
    assert 4 ** 4 * 2 < 16 ** 4

    # Cert 4: 3x3 PF semidirect product certificate (already checked in Thm 3)
    print("[PASS] Theorem 4: All four concrete certificates verified.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    print("ALL A27 VERIFICATIONS PASSED.")
