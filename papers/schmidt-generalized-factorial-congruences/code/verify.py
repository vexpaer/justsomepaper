#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete resolution and
strengthening of Conjecture 1 and Remark 1 of Maxie D. Schmidt,
"New Congruences and Finite Difference Equations for Generalized Factorial Functions",
INTEGERS, Vol. 18 (2018), #A78 (arXiv:1701.04741).

Checks:
  1. Exact Chu-Vandermonde identity and exact expansion (10a) for all n in [0..10],
     alpha in [-5..5], R in [-5..5].
  2. Exact equivalence between Schmidt's rational Pochhammer forms of (10b)/(10c)
     and the cleared-denominator integer forms for all alpha != 0.
  3. Core arithmetic divisibility k | alpha^(k-1) * p_k(-alpha, a) for all
     1 <= k <= 30, alpha in [-8..8], a in [-6..8].
  4. Strengthened term-by-term divisibility h * alpha^(t+1) | term10c and
     congruences (10b) mod (h*alpha, h) and (10c) mod (h*alpha^(t+1), h*alpha^t)
     across ALL integers h in [1..18] (prime and composite, odd and even),
     t in [0..4], n in [0..10], alpha in [-5..5], R in [-4..6].
  5. Sharpness of the extra factor alpha at (h=2, n=1, alpha=3, R=1, t=0) and
     the Section 3.1 odd-composite binomial gap at (h=9, k=3).
"""

from fractions import Fraction
from math import comb
import sys


def p_seq(n: int, alpha: int, R: int) -> int:
    res = 1
    for j in range(n):
        res *= R + j * alpha
    return res


def pochhammer(x: Fraction, k: int) -> Fraction:
    res = Fraction(1)
    for j in range(k):
        res *= x + j
    return res


def rhs_10b(n: int, h: int, alpha: int, R: int) -> int:
    return sum(
        comb(h, k) * ((-alpha) ** k) * p_seq(k, -alpha, R + (h - 1) * alpha) * p_seq(n - k, alpha, R)
        for k in range(n + 1)
    )


def rhs_10c(n: int, h: int, t: int, alpha: int, R: int) -> int:
    return sum(
        comb(h, k)
        * ((-1) ** k)
        * (alpha ** ((t + 1) * k))
        * p_seq(k, -alpha, R + (h - 1) * alpha)
        * p_seq(n - k, alpha, R)
        for k in range(n + 1)
    )


def verify_10a():
    checked = 0
    for n in range(11):
        for alpha in range(-5, 6):
            for R in range(-5, 6):
                lhs = p_seq(n, alpha, R)
                rhs = sum(
                    comb(n, k + 1)
                    * ((-1) ** k)
                    * p_seq(k + 1, -alpha, R + (n - 1) * alpha)
                    * p_seq(n - 1 - k, alpha, R)
                    for k in range(n)
                ) + (1 if n == 0 else 0)
                assert lhs == rhs, f"(10a) failed at n={n}, alpha={alpha}, R={R}"
                checked += 1
    print(f"  PASS: Exact (10a) verified across {checked} parameter tuples.")


def verify_pochhammer_equivalence():
    checked = 0
    for h in range(1, 9):
        for t in range(0, 4):
            for n in range(0, 7):
                for alpha in [-4, -3, -2, -1, 1, 2, 3, 5]:
                    for R in [-3, 0, 1, 4]:
                        int_val = rhs_10c(n, h, t, alpha, R)
                        rat_val = sum(
                            comb(h, k)
                            * (Fraction(alpha) ** (n + (t + 1) * k))
                            * pochhammer(1 - h - Fraction(R, alpha), k)
                            * pochhammer(Fraction(R, alpha), n - k)
                            for k in range(n + 1)
                        )
                        assert rat_val == Fraction(int_val), (
                            f"Pochhammer equivalence failed at h={h}, t={t}, n={n}, alpha={alpha}, R={R}"
                        )
                        checked += 1
    print(f"  PASS: Rational Pochhammer <-> integer form equivalence verified across {checked} tuples.")


def verify_core_divisibility():
    checked = 0
    for k in range(1, 31):
        for alpha in range(-8, 9):
            for a in range(-6, 9):
                val = (alpha ** (k - 1)) * p_seq(k, -alpha, a)
                assert val % k == 0, f"Core divisibility failed at k={k}, alpha={alpha}, a={a}"
                checked += 1
    print(f"  PASS: Core divisibility k | alpha^(k-1) * p_k(-alpha, a) verified across {checked} tuples.")


def verify_congruences_10b_10c():
    checked_10b = 0
    checked_10c = 0
    for h in range(1, 19):
        for alpha in range(-5, 6):
            for R in range(-4, 7):
                for n in range(0, 11):
                    diff_b = rhs_10b(n, h, alpha, R) - p_seq(n, alpha, R)
                    assert diff_b % h == 0
                    if alpha != 0:
                        assert diff_b % abs(h * alpha) == 0
                    checked_10b += 1

                    if alpha != 0:
                        for t in range(0, 5):
                            diff_c = rhs_10c(n, h, t, alpha, R) - p_seq(n, alpha, R)
                            assert diff_c % abs(h * (alpha ** t)) == 0
                            assert diff_c % abs(h * (alpha ** (t + 1))) == 0
                            checked_10c += 1
    print(
        f"  PASS: Strengthened (10b) verified across {checked_10b} tuples and "
        f"(10c) verified across {checked_10c} tuples (including composite h in [4,6,8,9,10,12,14,15,16,18])."
    )


def verify_sharpness_and_gap():
    diff = rhs_10c(1, 2, 0, 3, 1) - p_seq(1, 3, 1)
    assert diff == -24
    assert diff % (2 * 3) == 0
    assert diff % (2 * 9) != 0
    assert comb(9, 3) == 84 and comb(9, 3) % 9 != 0
    print("  PASS: Sharpness witness (diff=-24, 6|-24, 18∤-24) and Section 3.1 gap (C(9,3)=84, 9∤84) verified.")


def main():
    print("=== Independent Verification of Schmidt (INTEGERS 18, 2018, #A78) Conjecture 1 & Remark 1 ===")
    verify_10a()
    verify_pochhammer_equivalence()
    verify_core_divisibility()
    verify_congruences_10b_10c()
    verify_sharpness_and_gap()
    print("ALL INDEPENDENT CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
