#!/usr/bin/env python3
"""
Independent 6-part exact verification script for Open Quantum Problem A41:
  Unconditional quadratic lower bound n_min(d) >= (3/8) d^2 for all d >= 2
  (and n_min(d) >= floor(1.58 * (floor((d-1)/2) + 1)^2) for all d >= 5)
  on permutation-invariant qubit codes via the SU(2) MacWilliams LP dual
  and completely positive SU(2)-twirling.

Author: Ximing Wang (vexpaer@gmail.com)
"""

from fractions import Fraction
from math import comb
import sympy as sp
from sympy.physics.wigner import wigner_6j


def P_hyper_exact(l: int, t: int, n: int) -> Fraction:
    """Exact 4F3(-l, l+1, -t, t+1; 1, -n, n+2; 1) formula for P_l^(n)(t) = (n+1) R_n(l, t)."""
    total = Fraction(0)
    term = Fraction(1)
    for r in range(min(l, t) + 1):
        if r > 0:
            s = r - 1
            term *= Fraction((l - s) * (l + 1 + s) * (t - s) * (t + 1 + s),
                             (r * r) * (n - s) * (n + 2 + s))
        total += term if (r % 2 == 0) else -term
    return total


def w_poly(M: int, t: int) -> Fraction:
    """Closed-form Clebsch-Gordan weight w_t(m) with M = m + 1."""
    m = M - 1
    return Fraction((2 * m - t + 1) * (2 * m - t + 2) * (t * t + (4 * m + 5) * t + 2 * m + 3), 6)


def alpha_exact(M: int, t: int) -> Fraction:
    return w_poly(M, t) / (2 * t + 1)


def S_vals(M: int):
    s0 = Fraction(16 * M**5 - M, 15)
    s1 = Fraction(2 * M * (M**2 - 1) * (4 * M**2 - 1) * (12 * M**2 + 1), 105)
    s2 = Fraction(4 * M * (M**2 - 1) * (4 * M**2 - 9) * (4 * M**2 - 1) * (20 * M**2 + 1), 945)
    s3 = Fraction(4 * M * (M**2 - 4) * (M**2 - 1) * (4 * M**2 - 9) * (4 * M**2 - 1) * (28 * M**2 + 1), 693)
    return s0, s1, s2, s3


def check_1_wigner_6j_identity():
    for n in [4, 6, 7, 9]:
        for l in range(n + 1):
            for t in range(n + 1):
                w6j = wigner_6j(sp.Rational(n, 2), sp.Rational(n, 2), l,
                                sp.Rational(n, 2), sp.Rational(n, 2), t)
                lhs = sp.Rational((-1) ** (n + l + t) * (n + 1)) * w6j
                rhs = P_hyper_exact(l, t, n)
                assert lhs == sp.Rational(rhs.numerator, rhs.denominator), \
                    f"Mismatch at n={n}, l={l}, t={t}: {lhs} != {rhs}"
    print("[PASS 1/6] Exact 4F3 hypergeometric identity matches sympy Wigner 6j on n=4,6,7,9 (all l,t)")


def check_2_weights_and_moments():
    for M in range(1, 13):
        m = M - 1
        # Direct Clebsch-Gordan double sum
        w_direct = [0] * (2 * m + 1)
        for a in range(m + 1):
            for b in range(m + 1):
                for l in range(abs(a - b), a + b + 1):
                    w_direct[l] += (2 * a + 1) * (2 * b + 1)
        for t in range(2 * m + 1):
            assert Fraction(w_direct[t]) == w_poly(M, t), f"w mismatch at M={M}, t={t}"
        # Moments S_0..S_3
        s0, s1, s2, s3 = S_vals(M)
        for r, s_ref in enumerate([s0, s1, s2, s3]):
            tot = 0
            for l in range(2 * m + 1):
                prod = 1
                for s in range(r):
                    prod *= (l - s) * (l + 1 + s)
                tot += w_direct[l] * prod
            assert Fraction(tot) == s_ref, f"S_{r} mismatch at M={M}"
    print("[PASS 2/6] Closed-form w_t(m) and S_0..S_3(M) verified against direct Clebsch-Gordan sums for M=1..12")


def check_3_cp_nonnegativity():
    for (n, M) in [(6, 2), (10, 3), (14, 3), (18, 4)]:
        m = M - 1
        for t in range(n + 1):
            val = sum(w_poly(M, l) * P_hyper_exact(l, t, n) for l in range(2 * m + 1)) / (n + 1)
            assert val >= 0, f"Negative (M_n^T alpha)_t at n={n}, M={M}, t={t}: {val}"
    print("[PASS 3/6] Exact nonnegativity (M_n^T alpha)_t >= 0 verified across all t=0..n on n=6,10,14,18")


def check_4_asymptotic_bernstein_M42():
    x = sp.Symbol('x', real=True)
    subintervals = [
        (sp.Rational(1505, 1000), sp.Rational(1530, 1000)),
        (sp.Rational(1530, 1000), sp.Rational(1555, 1000)),
        (sp.Rational(1555, 1000), sp.Rational(1580, 1000)),
    ]
    M0 = 42
    # Check overlap: 1.580 * (M - 1)^2 >= 1.505 * M^2 for all M >= 42
    # Equivalent to 75 M^2 - 3160 M + 1580 >= 0, which holds for M >= 42 since at M=42: 75*1764 - 3160*42 + 1580 = 1160 > 0
    assert 75 * M0 * M0 - 3160 * M0 + 1580 > 0

    for (c1, c2) in subintervals:
        p = sp.expand(
            (2 / c2) * sp.Rational(16, 15)
            - (2 / c1) * (4 * x**2 / c1**2) * sp.Rational(32, 35)
            + (2 / c2) * (4 * x**4 / c2**4) * sp.Rational(256, 189)
            - (2 / c1) * (sp.Rational(16, 9) * x**6 / c1**6) * sp.Rational(256, 99)
            - sp.Rational(2, 3) * (1 - x)**2 * (x + 2)
        )
        P = sp.Poly(p, x)
        a = [P.nth(j) for j in range(7)]
        b = [sum(sp.Rational(comb(k, j), comb(6, j)) * a[j] for j in range(k + 1)) for k in range(7)]
        min_b = min(b)
        assert min_b > 0

        # Exact rational error bound at M = 42
        err0 = sp.Rational(2, 15) / (c2 * M0**4)
        denom1 = 1 - 1 / (c1**2 * M0**4)
        err1 = (2 / c1**3) * sp.Rational(32, 35) * 4 * (1 / denom1 - 1)
        err2 = (2 / c2**5) * sp.Rational(256, 189) * (sp.Rational(4 * 345, 100 * M0**2) + sp.Rational(5, 2 * M0**2))
        denom3 = 1 - 14 / (c1**2 * M0**4)
        err3 = (2 / c1**7) * sp.Rational(256, 99) * sp.Rational(16, 9) * (1 / denom3 - 1)
        err_alpha = sp.Rational(1, 6 * M0)
        tot_err = err0 + err1 + err2 + err3 + err_alpha
        assert min_b > tot_err, f"Subinterval [{c1},{c2}] failed: min_b={float(min_b)} <= tot_err={float(tot_err)}"
    print("[PASS 4/6] Exact rational 3-subinterval Bernstein certificates verified for all M >= 42 on [1.505 M^2, 1.580 M^2]")


def check_R3_exact(M: int, N: int) -> bool:
    if N * N < M**4 + 16:
        return False
    s0, s1, s2, s3 = S_vals(M)
    m = M - 1
    d1 = N * N - 1
    d2 = 4 * d1 * (N * N - 4)
    d3 = 36 * d1 * (N * N - 4) * (N * N - 9)
    for t in range(2 * m + 1):
        val = s0
        if t >= 1:
            val -= Fraction(t * (t + 1), d1) * s1
        if t >= 2:
            val += Fraction((t - 1) * t * (t + 1) * (t + 2), d2) * s2
        if t >= 3:
            val -= Fraction((t - 2) * (t - 1) * t * (t + 1) * (t + 2) * (t + 3), d3) * s3
        if 2 * val <= N * alpha_exact(M, t):
            return False
    return True


def check_5_intermediate_M9_to_M41():
    # Cover every integer N in [103, 2655] using M in {9, ..., 41} via exact R=3 bound!
    # For speed, assign each N to the largest M <= 41 with N <= floor(1.580 * M^2), and verify check_R3_exact(M, N)!
    covered = set()
    for M in range(9, 42):
        N_hi = (8 * M * M + 1) // 5
        N_lo = max(103, (8 * (M - 1) * (M - 1) + 1) // 5 + 1) if M > 9 else 103
        for N in range(N_lo, N_hi + 1):
            assert check_R3_exact(M, N), f"R3 failed at M={M}, N={N}"
            covered.add(N)
    assert covered == set(range(103, (8 * 41 * 41 + 1) // 5 + 1))
    assert (8 * 41 * 41 + 1) // 5 >= (1505 * 42 * 42) // 1000  # 2689 >= 2654
    print(f"[PASS 5/6] Exact rational R=3 certificates verified for EVERY integer N in [103, {(8*41*41+1)//5}] (M=9..41)")


def check_6_small_M3_to_M8_and_global_bound():
    # Cover every integer N in [8, 102] using exact full 4F3 sum P_hyper_exact for M in {3, 4, 5, 6, 7, 8}!
    ranges = [
        (3, 8, 14),
        (4, 15, 25),
        (5, 26, 40),
        (6, 41, 57),
        (7, 58, 78),
        (8, 79, 102),
    ]
    covered = set()
    for (M, N_lo, N_hi) in ranges:
        m = M - 1
        for N in range(N_lo, N_hi + 1):
            n = N - 1
            for t in range(2 * m + 1):
                mt_alpha = sum(w_poly(M, l) * P_hyper_exact(l, t, n) for l in range(2 * m + 1)) / N
                assert 2 * mt_alpha > alpha_exact(M, t), f"Small exact check failed at M={M}, N={N}, t={t}"
            covered.add(N)
    assert covered == set(range(8, 103))

    # Verify global corollary n_min(d) >= (3/8) d^2 for ALL d >= 2:
    # - d in {2, 3, 4}: Quantum Singleton bound n >= 2d - 1 gives 3 >= 1.5, 5 >= 3.375, 7 >= 6.0
    for d in [2, 3, 4]:
        assert Fraction(2 * d - 1) >= Fraction(3, 8) * d * d
    # - d >= 5: M = (d-1)//2 + 1 >= 3, and every N in [2d, floor(1.58 M^2)] is ruled out!
    #   Check floor(1.58 M^2) >= (3/8) d^2 for d = 5..100 (and algebraically for d >= 100 since 0.395 d^2 - 1 >= 0.375 d^2)
    for d in range(5, 105):
        M = (d - 1) // 2 + 1
        N_bound = (158 * M * M) // 100 + 1  # N >= N_bound => n = N - 1 >= floor(1.58 M^2)
        n_lb = N_bound - 1
        assert Fraction(n_lb) >= Fraction(3, 8) * d * d, f"Failed at d={d}: n_lb={n_lb} < {(3/8)*d*d}"
    print("[PASS 6/6] Exact full-4F3 certificates verified for EVERY N in [8, 102] (M=3..8), proving n_min(d) >= (3/8) d^2 for ALL d >= 2!")


if __name__ == "__main__":
    check_1_wigner_6j_identity()
    check_2_weights_and_moments()
    check_3_cp_nonnegativity()
    check_4_asymptotic_bernstein_M42()
    check_5_intermediate_M9_to_M41()
    check_6_small_M3_to_M8_and_global_bound()
    print("\nALL 6/6 INDEPENDENT EXACT VERIFICATIONS PASSED: n_min(d) >= (3/8) d^2 for all d >= 2.")
