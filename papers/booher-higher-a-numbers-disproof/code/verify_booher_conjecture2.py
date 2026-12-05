#!/usr/bin/env python3
"""
Independent zero-dependency verification script for the disproof of Conjecture 2
of J. Booher, J. Hsieh, R. Rivera, V. Tran, J. Upton, and C. Wu,
"Higher a-numbers in Z_p-towers via counting lattice points",
INTEGERS 26 (2026), #A78 (DOI: 10.5281/zenodo.20931130).
"""

from fractions import Fraction


def mu_def2(p: int, d: int, i: int) -> int:
    """Verbatim Definition 2: lexicographic comparison of base-p integer & fractional digits of (p+1)i/d."""
    q, rem = divmod((p + 1) * i, d)
    if rem == 0:
        return q
    int_digits = []
    tmp = q
    while tmp > 0:
        int_digits.append(tmp % p)
        tmp //= p
    cur_rem = rem
    idx = 0
    while True:
        cur_rem *= p
        frac_d = cur_rem // d
        cur_rem %= d
        int_d = int_digits[idx] if idx < len(int_digits) else 0
        if int_d > frac_d:
            return q
        if int_d < frac_d:
            return q + 1
        idx += 1


def a_r_theorem1(p: int, d: int, r: int, n: int) -> int:
    """Verbatim Theorem 1: a_r(X_n) = r(p-1) t_n (t_n + 1) / (2d) + #Delta_n."""
    pn = p ** n
    tn = (d * pn) // ((p - 1) * r + (p + 1))
    num = r * (p - 1) * tn * (tn + 1)
    assert num % (2 * d) == 0
    term1 = num // (2 * d)
    max_i = (d * pn) // (p + 1) + 2
    delta = 0
    for i in range(tn + 1, max_i + 1):
        m = mu_def2(p, d, i)
        if m <= pn - 1:
            delta += pn - m
    return term1 + delta


def r_tower(k: int) -> int:
    """r_0 = 4, r_{k+1} = (r_k + 1) * 7 + 1 = (16 * 7^k - 4) / 3."""
    val = (16 * (7 ** k) - 4) // 3
    assert 3 * val + 4 == 16 * (7 ** k)
    return val


def closed_form_a_rk(k: int, n: int) -> int:
    """Our exact closed-form formula for a_{r_k}(X_n) at p = 7, d = 6 (n >= k + 1)."""
    assert n >= k + 1
    p7k = 7 ** k
    p72n = 7 ** (2 * n)
    if (n - k) % 2 == 0:
        num = 3 * (4 * p7k - 1) * p72n + 16 * p7k * (n - k) + p7k * (4 - 13 * p7k)
        den = 32 * p7k
    else:
        num = 9 * (4 * p7k - 1) * p72n + 48 * p7k * (n - k) + p7k * (28 - 55 * p7k)
        den = 96 * p7k
    assert num % den == 0
    return num // den


def closed_form_nu_rk(k: int, n: int) -> Fraction:
    """Exact periodic function nu_{r_k}(n) for p = 7, d = 6, n >= k + 1."""
    if (n - k) % 2 == 0:
        return Fraction(4 - 13 * (7 ** k) - 16 * k, 32)
    else:
        return Fraction(28 - 55 * (7 ** k) - 48 * k, 96)


def main():
    print("=== 1. Verifying exact tower recurrence r_{k+1} = (r_k + 1)*7 + 1 ===")
    for k in range(10):
        assert r_tower(k + 1) == (r_tower(k) + 1) * 7 + 1
    print("PASS: r_0=4, r_1=36, r_2=260, r_3=1828, ... satisfies r_{k+1} = (r_k + 1)*7 + 1.")

    print("=== 2. Verifying exact Theorem 1 lattice-point counts vs closed form (p=7, d=6) ===")
    for k in range(4):
        rk = r_tower(k)
        for n in range(k + 1, 7):
            direct = a_r_theorem1(7, 6, rk, n)
            formula = closed_form_a_rk(k, n)
            assert direct == formula, f"Mismatch at k={k}, n={n}: direct={direct}, formula={formula}"
            main_term = Fraction(3 * (4 * (7 ** k) - 1), 32 * (7 ** k)) * (7 ** (2 * n))
            nu = Fraction(direct) - main_term - Fraction(n, 2)
            assert nu == closed_form_nu_rk(k, n)
            print(f"  k={k}, r_k={rk:4d}, n={n}: a_{{r_k}}(X_{n}) = {direct:12d}, nu = {str(nu):>8s}  [EXACT MATCH]")

    print("=== 3. Verifying exact alternating jump (7^k - 1)/6 for k = 0..10 ===")
    for k in range(11):
        nu_even = closed_form_nu_rk(k, k + 2)
        nu_odd = closed_form_nu_rk(k, k + 1)
        jump = nu_even - nu_odd
        expected = Fraction(7 ** k - 1, 6)
        assert jump == expected, f"Jump mismatch at k={k}: got {jump}, expected {expected}"
        if k == 0:
            assert jump == 0, "k=0 must have jump 0 (minimal period 1)"
        else:
            assert jump > 0, f"k={k} must have nonzero jump (minimal period 2)"
    print("PASS: Jump = (7^k - 1)/6 verified for k = 0..10 (period 1 at k=0; period 2 for all k >= 1).")

    print("=== 4. Verifying complementary positive result for d in {1, 2} ===")
    for p in [3, 5, 7, 11]:
        for d in [1, 2]:
            if (p - 1) % d != 0:
                continue
            for r0 in range(1, 10):
                r1 = (r0 + 1) * p + 1
                g0 = Fraction((p - 1) * r0 + (p + 1), d)
                g1 = Fraction((p - 1) * r1 + (p + 1), d)
                assert g1 == p * g0
                for n in range(1, 8):
                    fr0 = (g0.denominator * (p ** n)) % g0.numerator
                    fr1 = (g1.denominator * (p ** (n + 1))) % g1.numerator
                    q0 = Fraction(1, 2) * g0 * Fraction(fr0, g0.numerator) * (1 - Fraction(fr0, g0.numerator))
                    q1 = Fraction(1, 2) * g1 * Fraction(fr1, g1.numerator) * (1 - Fraction(fr1, g1.numerator))
                    assert q1 == p * q0
    print("PASS: A_{gamma_1^-1}(n+1) = p * A_{gamma_0^-1}(n) verified for all tested d in {1, 2}.")

    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
