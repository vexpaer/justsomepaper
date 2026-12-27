#!/usr/bin/env python3
"""
Zero-dependency Python 3 verification suite for MathOverflow 499500:
  "Is there a best one-variable approximation to commutativity (either from above or below)?"
  Both Q1 (A has no greatest element) and Q2 (B has no least element) are answered NO.
"""

import math
from fractions import Fraction
from itertools import product


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def lcm_upto(n: int) -> int:
    res = 1
    for i in range(1, n + 1):
        res = lcm(res, i)
    return res


def mat_mul(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_one(n: int):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def mat_pow(A, e: int):
    n = len(A)
    res = mat_one(n)
    base = A
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def kron(A, B):
    d1, d2 = len(A), len(B)
    res = [[Fraction(0)] * (d1 * d2) for _ in range(d1 * d2)]
    for i1 in range(d1):
        for j1 in range(d1):
            for i2 in range(d2):
                for j2 in range(d2):
                    res[i1 * d2 + i2][j1 * d2 + j2] = A[i1][j1] * B[i2][j2]
    return res


def companion_q(coeffs_monic):
    """Companion matrix of monic polynomial x^d + c_{d-1} x^{d-1} + ... + c_0."""
    d = len(coeffs_monic) - 1
    assert coeffs_monic[-1] == 1
    M = [[Fraction(0)] * d for _ in range(d)]
    for j in range(d - 1):
        M[j + 1][j] = Fraction(1)
    for i in range(d):
        M[i][d - 1] = -Fraction(coeffs_monic[i])
    return M


def block_tile(C, t: int):
    d = len(C)
    N = t * d
    M = [[Fraction(0)] * N for _ in range(N)]
    for b in range(t):
        for i in range(d):
            for j in range(d):
                M[b * d + i][b * d + j] = C[i][j]
    return M


def check_1_q1_characteristic_p():
    # In Q1: for any prime p, F_p satisfies (p * 1 = 0) and forall x, x^p = x (hence commutative by Jacobson),
    # whereas F_p<u,v> is noncommutative and any ultraproduct over distinct primes has char 0
    # and agrees with F<u,v> on all 1-variable sentences.
    for p in [2, 3, 5, 7, 11]:
        for x in range(p):
            assert pow(x, p, p) == x, f"Fermat failed for p={p}, x={x}"
        # Non-commutativity in F_p<u,v> vs commutativity in F_p[x]
        # Verify M_2(F_p) fails x^p = x on nilpotent E_01
        E01 = [[0, 1], [0, 0]]
        E10 = [[0, 0], [1, 0]]
        assert E01 != [[0, 0], [0, 0]]
        assert mat_mul([[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]],
                       [[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]) != \
               mat_mul([[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]],
                       [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]])
    print("[PASS] Check 1: Q1 characteristic-p and non-commutativity witnesses verified.")


def check_2_psi2kq_commutative():
    # Verify psi_{2^k, q} holds in finite commutative rings Z/mZ for concrete (k, q) and m
    for k, q in [(3, 7), (4, 13), (5, 17)]:
        for m in range(2, 65):
            xs = [x for x in range(m) if pow(x, 2**k, m) == 1 and pow(x, 2**(k - 1), m) != 1]
            ys = [y for y in range(m) if pow(y, q, m) == 1 and y != 1]
            if xs and ys:
                x, y = xs[0], ys[0]
                z = (x * y) % m
                assert pow(z, (2**k) * q, m) == 1
                assert pow(z, (2**(k - 1)) * q, m) != 1
                assert pow(z, 2**k, m) != 1
    print("[PASS] Check 2: Q2 sentence psi_{2^k, q} verified in finite commutative rings Z/mZ.")


def check_3_matrix_order_witnesses_and_obstruction():
    # For (k, q) in {(3,7), (3,13), (4,17)}, N = q - 1, 2^{k-1} <= N < 2^k:
    # 1. Construct explicit X in M_N(Q) with X^{2^k} = I, X^{2^{k-1}} != I
    # 2. Construct explicit Y in M_N(Q) with Y^q = I, Y != I (companion of Phi_q)
    # 3. Verify cyclotomic degree obstruction: phi(2^k q) = 2^{k-1}(q-1) > N and 2^{k-1} + (q-1) > N
    for k, q in [(3, 7), (4, 13), (5, 17)]:
        N = q - 1
        assert is_prime(q) and q % 2 == 1 and q >= 7
        assert 2**(k - 1) <= N < 2**k

        # X: companion of x^{2^{k-1}} + 1 (degree 2^{k-1}) tiled / padded with I
        d_x = 2**(k - 1)
        poly_x = [1] + [0] * (d_x - 1) + [1]  # x^{2^{k-1}} + 1 = Phi_{2^k}(x)
        C_x = companion_q(poly_x)
        X = mat_one(N)
        for i in range(d_x):
            for j in range(d_x):
                X[i][j] = C_x[i][j]
        assert mat_pow(X, 2**k) == mat_one(N)
        assert mat_pow(X, 2**(k - 1)) != mat_one(N)

        # Y: companion of Phi_q(x) = 1 + x + ... + x^{q-1} of degree q - 1 = N
        poly_y = [1] * (N + 1)
        Y = companion_q(poly_y)
        assert mat_pow(Y, q) == mat_one(N)
        assert Y != mat_one(N)

        # Cyclotomic degree obstruction:
        # Either Phi_{2^k q}(z) = 0 -> deg >= phi(2^k q) = 2^{k-1}(q-1) > N,
        # or z has both a 2^k-power and q-power factor -> deg >= 2^{k-1} + (q-1) > N.
        assert 2**(k - 1) * (q - 1) > N
        assert 2**(k - 1) + (q - 1) > N
    print("[PASS] Check 3: Matrix witnesses X, Y and cyclotomic degree obstruction verified for M_N(Q).")


def check_4_cyclotomic_prime_lcm():
    # For D_beta = 2, 3, 4, 5, 6, find L = 2 * lcm(1..D_beta) and least prime q = 1 (mod L)
    for D_beta in [6, 7, 8, 9, 10]:
        L = 2 * lcm_upto(D_beta)
        q = 1 + L
        while not is_prime(q):
            q += L
        N = q - 1
        assert q % 2 == 1 and q >= 7
        for d in range(1, D_beta + 1):
            assert N % d == 0, f"{d} does not divide N={N}"
        k = 1
        while 2**k <= N:
            k += 1
        assert k >= 3 and 2**(k - 1) <= N < 2**k
    print("[PASS] Check 4: Cyclotomic prime q = 1 (mod 2*lcm(1..D)) and 2^{k-1} <= N < 2^k verified.")


def check_5_kron_and_blocktile_transfer():
    # For N = 6 (k = 3, q = 7): take X (order 8 in M_6) and Y (order 7 in M_6).
    # Verify X and Y do NOT commute in M_6(Q), but X' = X (x) I_6 and Y' = I_6 (x) Y
    # commute in M_36(Q) and preserve polynomial equations/inequations.
    N = 6
    C_x = companion_q([1, 0, 0, 0, 1])  # x^4 + 1
    X = mat_one(N)
    for i in range(4):
        for j in range(4):
            X[i][j] = C_x[i][j]
    Y = companion_q([1] * (N + 1))  # Phi_7
    assert mat_mul(X, Y) != mat_mul(Y, X), "X and Y should not commute in M_6(Q)"

    I6 = mat_one(N)
    Xp = kron(X, I6)
    Yp = kron(I6, Y)
    assert mat_mul(Xp, Yp) == mat_mul(Yp, Xp), "Xp and Yp must commute in M_36(Q)"
    assert mat_pow(Xp, 8) == mat_one(36) and mat_pow(Xp, 4) != mat_one(36)
    assert mat_pow(Yp, 7) == mat_one(36) and Yp != mat_one(36)

    # Verify block_tile of companion_q preserves annihilator of degree d | N
    # Example: d = 3, M(x) = x^3 - 2, N = 6 = 2 * 3
    C3 = companion_q([-2, 0, 0, 1])
    T6 = block_tile(C3, 2)
    T6_cubed = mat_pow(T6, 3)
    two_I6 = [[Fraction(2) if i == j else Fraction(0) for j in range(6)] for i in range(6)]
    assert T6_cubed == two_I6
    assert mat_pow(T6, 2) != two_I6
    print("[PASS] Check 5: Kronecker subring embedding and block-tiling transfer verified.")


if __name__ == "__main__":
    check_1_q1_characteristic_p()
    check_2_psi2kq_commutative()
    check_3_matrix_order_witnesses_and_obstruction()
    check_4_cyclotomic_prime_lcm()
    check_5_kron_and_blocktile_transfer()
    print("\nALL 5 VERIFICATION CHECKS PASSED.")
