#!/usr/bin/env python3
"""
Independent finite/randomized smoke checks for the B19 lattice-arithmetic artifact.
These checks are supplementary; the Lean kernel is the proof authority.
"""
import random


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def mat_mul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat_T3(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def verify_theorem1_bravais_duality():
    B_SC = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    B_BCC = [[2, 0, 1], [0, 2, 1], [0, 0, 1]]
    B_FCC = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]

    assert det3(B_SC) == 1
    assert det3(B_BCC) == 4
    assert det3(B_FCC) == -2

    min_bcc = min(
        x * x + y * y + z * z
        for x in range(-4, 5)
        for y in range(-4, 5)
        for z in range(-4, 5)
        if (x, y, z) != (0, 0, 0) and (x % 2 == y % 2 == z % 2)
    )
    assert min_bcc == 3

    min_fcc = min(
        x * x + y * y + z * z
        for x in range(-4, 5)
        for y in range(-4, 5)
        for z in range(-4, 5)
        if (x, y, z) != (0, 0, 0) and ((x + y + z) % 2 == 0)
    )
    assert min_fcc == 2

    P = mat_mul3(mat_T3(B_BCC), B_FCC)
    assert all(P[i][j] % 2 == 0 for i in range(3) for j in range(3))
    assert det3(P) == det3(B_BCC) * det3(B_FCC) == -8

    rng = random.Random(20261205)
    for _ in range(200):
        p = rng.randint(0, 1)
        u = [2 * rng.randint(-5, 5) + p for _ in range(3)]
        v0, v1 = rng.randint(-5, 5), rng.randint(-5, 5)
        v2 = 2 * rng.randint(-5, 5) - (v0 + v1)
        v = [v0, v1, v2]
        assert (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 2 == 0
    print("[PASS] Theorem 1 smoke checks: lattice covolumes, shortest norms and dot parity.")


def verify_theorem2_hermite():
    assert 16 < 27 < 32
    for k in [1, 2, 3, 5, -4]:
        for lam2, det in [(1, 1), (3, 4), (2, -2)]:
            lam2_s = (k ** 2) * lam2
            det_s = (k ** 3) * det
            assert (lam2_s ** 3) * (det ** 2) == (lam2 ** 3) * (det_s ** 2)
    print("[PASS] Theorem 2 smoke checks: Hermite-cube integer identities.")


def verify_theorem3_jellium_scaling():
    rng = random.Random(20261206)
    for _ in range(200):
        K = rng.randint(1, 50)
        M = rng.randint(1, 50)
        rs = rng.randint(1, 100)
        assert (K - M * rs < 0) == (K < M * rs)
        lhs = 4 * K * (K - M * rs) + (M * M) * (rs * rs)
        rhs = (2 * K - M * rs) ** 2
        assert lhs == rhs and rhs >= 0
    print("[PASS] Theorem 3 smoke checks: completed-square arithmetic.")


def verify_theorem4_certificates():
    assert -1444231 < -1444151 < -1418649
    assert -895929 < -895873 < -880059
    print("[PASS] Theorem 4 smoke checks: supplied finite integer comparisons.")


if __name__ == "__main__":
    verify_theorem1_bravais_duality()
    verify_theorem2_hermite()
    verify_theorem3_jellium_scaling()
    verify_theorem4_certificates()
    print("ALL B19 SMOKE CHECKS PASSED.")
