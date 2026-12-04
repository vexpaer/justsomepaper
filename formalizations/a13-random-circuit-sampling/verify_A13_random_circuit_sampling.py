#!/usr/bin/env python3
"""
Independent Python 3 verification for Open Quantum Problem A13:
Approximate Hardness of Random-Circuit Sampling.

Verifies:
1. Theorem 1: Movassagh's rational Cayley path over Z[i] / C:
   - General Hermitian generator H: A(t) = I + i*t*H, B(t) = I - i*t*H satisfy
     A(t)^dag = B(t), A(t) B(t) = B(t) A(t) = I + t^2 H^2, and exact unitarity
     of U(t) = A(t) B(t)^{-1}.
   - Involutory Hermitian generator (H^2 = I): exact cleared-denominator
     quadratic Cayley path U_tilde(t) = (1 - t^2) I + 2 i t H satisfies
     U_tilde(t)^dag U_tilde(t) = (1 + t^2)^2 I, U_tilde(0) = I, U_tilde(1) = 2 i H.
2. Theorem 2: Exact polynomial degree bounds for m-layer circuits (entry degree
   <= m * delta) and squared output probabilities (degree <= 2 * m * delta).
3. Theorem 3: Universal (D+1)-th forward-difference annihilation for degree-<= D
   polynomials, and exact LXEB collision-variance identity
   2 N sum w_x^2 - 2 (sum w_x)^2 = sum_{x,y} (w_x - w_y)^2 (hence F_XEB >= 0
   with equality iff uniform).
4. Theorem 4: All concrete machine-checked certificate instances matching
   A13_Random_Circuit_Sampling.lean.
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


def fwd_diff(m, f, x0):
    if m == 0:
        return f(x0)
    return fwd_diff(m - 1, f, x0 + 1) - fwd_diff(m - 1, f, x0)


I2 = [[1, 0], [0, 1]]
X2 = [[0, 1], [1, 0]]
Y2 = [[0, -1j], [1j, 0]]
Z2 = [[1, 0], [0, -1]]


def cayley_num(H, t):
    return mat_add(mat_id(len(H)), mat_scale(1j * t, H))


def cayley_den(H, t):
    return mat_add(mat_id(len(H)), mat_scale(-1j * t, H))


def cayley_involutory(H, t):
    d = len(H)
    return mat_add(mat_scale(1 - t * t, mat_id(d)), mat_scale(2j * t, H))


def verify_theorem_1():
    rng = random.Random(20261204)
    # 1(a) General Hermitian H (d=3)
    for _ in range(15):
        H = [[0] * 3 for _ in range(3)]
        for i in range(3):
            H[i][i] = rng.randint(-3, 3)
            for j in range(i + 1, 3):
                z = complex(rng.randint(-3, 3), rng.randint(-3, 3))
                H[i][j] = z
                H[j][i] = z.conjugate()
        assert dag(H) == H
        for t in (-2, -1, 0, 1, 3):
            A = cayley_num(H, t)
            B = cayley_den(H, t)
            assert dag(A) == B and dag(B) == A
            norm_mat = mat_add(mat_id(3), mat_scale(t * t, mat_mul(H, H)))
            assert mat_mul(A, B) == norm_mat
            assert mat_mul(B, A) == norm_mat

    # 1(b) Involutory Hermitian H (Pauli X, Y, Z, SWAP)
    SWAP = [
        [1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 1],
    ]
    for H in (X2, Y2, Z2, SWAP):
        d = len(H)
        assert dag(H) == H and mat_mul(H, H) == mat_id(d)
        assert cayley_involutory(H, 0) == mat_id(d)
        assert cayley_involutory(H, 1) == mat_scale(2j, H)
        for t in range(-4, 5):
            U = cayley_involutory(H, t)
            scale = (1 + t * t) ** 2
            assert mat_mul(dag(U), U) == mat_scale(scale, mat_id(d))
            assert mat_mul(U, dag(U)) == mat_scale(scale, mat_id(d))
    print("[PASS] Theorem 1: Movassagh rational Cayley path & involutory unitarity verified.")


def verify_theorem_2_and_3():
    # 2-layer Cayley circuit C(t) = U_Z(t) * U_X(t): each layer degree 2 => circuit degree 4 => prob degree 8
    def prob_2layer(t):
        C = mat_mul(cayley_involutory(Z2, t), cayley_involutory(X2, t))
        c00 = C[0][0]
        val = c00.conjugate() * c00
        assert abs(val.imag) < 1e-12
        return int(round(val.real))

    # Forward difference of order 9 must vanish identically for all t0
    for t0 in range(-3, 4):
        assert fwd_diff(9, prob_2layer, t0) == 0

    # 3-layer Cayley circuit C(t) = U_Y(t) * U_Z(t) * U_X(t): circuit degree 6 => prob degree 12
    def prob_3layer(t):
        C = mat_mul(cayley_involutory(Y2, t), mat_mul(cayley_involutory(Z2, t), cayley_involutory(X2, t)))
        c00 = C[0][0]
        val = c00.conjugate() * c00
        assert abs(val.imag) < 1e-12
        return int(round(val.real))

    for t0 in (-1, 0, 1):
        assert fwd_diff(13, prob_3layer, t0) == 0

    # LXEB collision-variance identity over random weight vectors
    rng = random.Random(43)
    for N in (1, 2, 4, 8):
        for _ in range(20):
            w = [rng.randint(-5, 10) for _ in range(N)]
            S = sum(w)
            Q = sum(x * x for x in w)
            lhs = 2 * N * Q - 2 * S * S
            rhs = sum((w[i] - w[j]) ** 2 for i in range(N) for j in range(N))
            assert lhs == rhs
            assert N * Q >= S * S
            if all(x == w[0] for x in w):
                assert N * Q == S * S
    print("[PASS] Theorems 2 & 3: Circuit degree bounds, forward-difference annihilation, and LXEB variance verified.")


def verify_theorem_4():
    # Cert 1: Pauli-X Cayley at t=2
    U = cayley_involutory(X2, 2)
    assert U == [[-3, 4j], [4j, -3]]
    assert mat_mul(dag(U), U) == mat_scale(25, I2)

    # Cert 2: 2-layer Cayley probability 9th forward difference = 0
    def p2(t):
        C = mat_mul(cayley_involutory(Z2, t), cayley_involutory(X2, t))
        return int(round((C[0][0].conjugate() * C[0][0]).real))
    assert fwd_diff(9, p2, 0) == 0

    # Cert 3: Uniform vs non-uniform LXEB collision excess on N=4
    w_unif = [1, 1, 1, 1]
    assert 4 * sum(x * x for x in w_unif) - sum(w_unif) ** 2 == 0
    w_pt = [0, 1, 1, 2]
    assert 4 * sum(x * x for x in w_pt) - sum(w_pt) ** 2 == 8
    print("[PASS] Theorem 4: All concrete certificates verified.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2_and_3()
    verify_theorem_4()
    print("ALL A13 VERIFICATIONS PASSED.")
