#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for the resolution of
Kowitz & Zhao (JIS Vol. 29 (2026), Article 26.5.8), Conjecture 26:
The sequence a_n = sum_{k=0}^n C(n, k) C_{n-k} F_k (OEIS A277220) is log-balanced for n >= 1.

Uses only Python 3 standard library (exact arbitrary-precision integers; zero floating point).
"""

import math
from dataclasses import dataclass


@dataclass(frozen=True)
class ZSqrt5:
    """Exact element re + im * sqrt(5) of Z[sqrt(5)]."""
    re: int
    im: int

    def __add__(self, other: "ZSqrt5") -> "ZSqrt5":
        return ZSqrt5(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "ZSqrt5") -> "ZSqrt5":
        return ZSqrt5(self.re - other.re, self.im - other.im)

    def __mul__(self, other: "ZSqrt5") -> "ZSqrt5":
        return ZSqrt5(
            self.re * other.re + 5 * self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def nonneg(self) -> bool:
        """Exact sign decision for re + im * sqrt(5) >= 0."""
        a, b = self.re, self.im
        if a >= 0 and b >= 0:
            return True
        if a >= 0 and b < 0:
            return 5 * b * b <= a * a
        if a < 0 and b >= 0:
            return a * a <= 5 * b * b
        return False

    def __le__(self, other: "ZSqrt5") -> bool:
        return (other - self).nonneg()


def of_int(k: int) -> ZSqrt5:
    return ZSqrt5(k, 0)


def catalan(m: int) -> int:
    return math.comb(2 * m, m) // (m + 1)


def fib_lucas_tables(N: int):
    F = [0, 1]
    L = [2, 1]
    for _ in range(2, N + 1):
        F.append(F[-1] + F[-2])
        L.append(L[-1] + L[-2])
    return F, L


def compute_ab_direct(N: int):
    F, L = fib_lucas_tables(N)
    C = [catalan(m) for m in range(N + 1)]
    a = []
    b = []
    for n in range(N + 1):
        an = sum(math.comb(n, k) * C[n - k] * F[k] for k in range(n + 1))
        bn = sum(math.comb(n, k) * C[n - k] * L[k] for k in range(n + 1))
        a.append(an)
        b.append(bn)
    return a, b


def compute_ab_fast(N: int):
    a = [0, 1]
    b = [2, 3]
    for n in range(1, N):
        num_a = (10 * n + 6) * a[n] + (2 * n + 2) * b[n] - n * (7 * a[n - 1] + 5 * b[n - 1])
        num_b = (10 * n + 6) * b[n] + 5 * (2 * n + 2) * a[n] - n * (7 * b[n - 1] + 25 * a[n - 1])
        den = 2 * (n + 2)
        assert num_a % den == 0 and num_b % den == 0
        a.append(num_a // den)
        b.append(num_b // den)
    return a, b


def main() -> None:
    N_direct = 80
    N_fast = 300

    # 1. Cross-check OEIS A277220 initial terms and direct vs. fast recurrence
    a_dir, b_dir = compute_ab_direct(N_direct)
    a, b = compute_ab_fast(N_fast)

    expected_oeis = [
        0, 1, 3, 11, 43, 180, 790, 3590, 16745, 79705,
        385615, 1890747, 9375216, 46931897, 236873261,
    ]
    assert a_dir[:len(expected_oeis)] == expected_oeis, "OEIS A277220 mismatch!"
    assert a_dir == a[:N_direct + 1], "a_n direct vs fast mismatch!"
    assert b_dir == b[:N_direct + 1], "b_n direct vs fast mismatch!"
    print(f"[PASS] Direct binomial sum matches fast recurrence for n = 0..{N_direct} and OEIS A277220.")

    # 2. Verify exact 3-term recurrences in Z[sqrt(5)] for U_n and V_n
    U = [ZSqrt5(b[n], a[n]) for n in range(N_fast + 1)]
    V = [ZSqrt5(b[n], -a[n]) for n in range(N_fast + 1)]
    gamma = ZSqrt5(9, 1)

    for n in range(1, N_fast):
        lhs_U = of_int(2 * (n + 2)) * U[n + 1] + of_int(n) * ZSqrt5(7, 5) * U[n - 1]
        rhs_U = ZSqrt5(10 * n + 6, 2 * n + 2) * U[n]
        assert lhs_U == rhs_U, f"U_rec failed at n={n}"

        lhs_V = of_int(2 * (n + 2)) * V[n + 1]
        rhs_V = ZSqrt5(10 * n + 6, -(2 * n + 2)) * V[n] + of_int(n) * ZSqrt5(-7, 5) * V[n - 1]
        assert lhs_V == rhs_V, f"V_rec failed at n={n}"
    print(f"[PASS] Exact Z[sqrt(5)] 3-term recurrences for U_n and V_n verified for n = 1..{N_fast - 1}.")

    # 3. Verify V_nonneg, V_upper, U_ratio_lower, U_ratio_upper, U_step_ge5, V_decay
    for n in range(N_fast + 1):
        assert of_int(0) <= V[n], f"V_nonneg failed at n={n}"
        assert of_int(2 ** n) * V[n] <= of_int(2 * (7 ** n)), f"V_upper failed at n={n}"
        if n >= 1 and n < N_fast:
            assert of_int(2 * n) * gamma * U[n] <= of_int(2 * (2 * n + 3)) * U[n + 1], f"U_ratio_lower failed at n={n}"
        if n >= 2 and n < N_fast:
            assert of_int(2 * (2 * n + 4)) * U[n + 1] <= of_int(2 * n + 1) * gamma * U[n], f"U_ratio_upper failed at n={n}"
        if n >= 14 and n < N_fast:
            assert of_int(5) * U[n] <= U[n + 1], f"U_step_ge5 failed at n={n}"
        if n >= 31:
            assert of_int(10 * n * n) * V[n] <= U[n], f"V_decay failed at n={n}"
    print(f"[PASS] All Z[sqrt(5)] sandwich & exponential-decay lemmas verified through n = {N_fast}.")

    # 4. Verify positivity, log-convexity, and log-concavity of a_n / n! for n = 1..N_fast-1
    for n in range(1, N_fast):
        assert a[n] > 0, f"a_pos failed at n={n}"
    for n in range(2, N_fast):
        assert a[n] * a[n] <= a[n - 1] * a[n + 1], f"log-convexity failed at n={n}"
        assert n * a[n - 1] * a[n + 1] <= (n + 1) * a[n] * a[n], f"log-concavity of a_n/n! failed at n={n}"
    print(f"[PASS] Conjecture 26 (positivity, log-convexity, log-concavity of a_n/n!) verified for n = 1..{N_fast - 1}.")


if __name__ == "__main__":
    main()
