#!/usr/bin/env python3
"""
Independent exact rational verification script for MathOverflow 203695:
"Some q-analogues of sum_{j=-k}^k (-1)^j C(n, k-j) C(n, k+j) = C(n, k)"
"""
from fractions import Fraction


def q_poch(a: Fraction, q: Fraction, n: int) -> Fraction:
    res = Fraction(1)
    cur = a
    for _ in range(n):
        res *= (1 - cur)
        cur *= q
    return res


def q_binom(n: int, k: int, q: Fraction) -> Fraction:
    if k < 0 or k > n:
        return Fraction(0)
    num = Fraction(1)
    den = Fraction(1)
    for i in range(k):
        num *= (1 - q ** (n - i))
        den *= (1 - q ** (i + 1))
    return num / den


def sign(j: int) -> int:
    return -1 if (j % 2 != 0) else 1


def test_suite_1_conjecture1() -> bool:
    """Verify Conjecture 1: a(j) = 3*C(j,2) for all 0 <= k <= n <= 14."""
    for q in [Fraction(2), Fraction(3), Fraction(5, 2)]:
        for n in range(0, 15):
            for k in range(0, n + 1):
                lhs = sum(
                    sign(j) * (q ** (3 * j * (j - 1) // 2)) * q_binom(n, k - j, q) * q_binom(n, k + j, q)
                    for j in range(-k, k + 1)
                )
                rhs = (q ** k + q ** (n - k) - q ** n) * q_binom(n, k, q)
                assert lhs == rhs, f"Conj 1 mismatch at n={n}, k={k}, q={q}"
    print("Suite 1 (Conjecture 1: a(j) = 3*C(j,2), 0 <= k <= n <= 14): PASS")
    return True


def test_suite_2_conjecture2() -> bool:
    """Verify Conjecture 2: a(j) = 2*C(j,2) for all 1 <= k <= n <= 14 (and k=0)."""
    for q in [Fraction(2), Fraction(3), Fraction(5, 2)]:
        for n in range(0, 15):
            for k in range(0, n + 1):
                lhs = sum(
                    sign(j) * (q ** (j * (j - 1))) * q_binom(n, k - j, q) * q_binom(n, k + j, q)
                    for j in range(-k, k + 1)
                )
                if k == 0:
                    rhs = Fraction(1)
                else:
                    rhs = (
                        (q ** k)
                        * q_binom(n, k, q)
                        * q_poch(-(q ** (n - k + 1)), q, k - 1)
                        * (1 + q ** (n - 2 * k))
                        / q_poch(-q, q, k)
                    )
                assert lhs == rhs, f"Conj 2 mismatch at n={n}, k={k}, q={q}"
    print("Suite 2 (Conjecture 2: a(j) = 2*C(j,2), 0 <= k <= n <= 14): PASS")
    return True


def test_suite_3_gf_telescoping() -> bool:
    """Verify the generating-function recurrence A(n,k) - A(n,k-1) for Conjecture 2."""
    for q in [Fraction(2), Fraction(3)]:
        for n in range(1, 13):
            for k in range(1, n + 1):
                G_curr = (
                    ((-1) ** k)
                    * (q ** (k * k))
                    * q_binom(n, k, q)
                    * q_poch(-(q ** (n - k + 1)), q, k - 1)
                    * (q ** k + q ** (n - k))
                    / q_poch(-q, q, k)
                )
                if k == 1:
                    G_prev = Fraction(1)
                else:
                    G_prev = (
                        ((-1) ** (k - 1))
                        * (q ** ((k - 1) * (k - 1)))
                        * q_binom(n, k - 1, q)
                        * q_poch(-(q ** (n - k + 2)), q, k - 2)
                        * (q ** (k - 1) + q ** (n - k + 1))
                        / q_poch(-q, q, k - 1)
                    )
                rhs = ((-1) ** k) * (q ** ((k - 1) * (k - 2))) * (
                    (q ** (2 * k - 2)) * q_binom(n, k, q ** 2) + (q ** n) * q_binom(n, k - 1, q ** 2)
                )
                assert G_curr - G_prev == rhs, f"GF recurrence fail at n={n}, k={k}"
    print("Suite 3 (Generating-function telescoping recurrence for Conj 2): PASS")
    return True


def test_suite_4_wz_and_watson() -> bool:
    """Verify q-Pfaff-Saalschutz, limiting 6phi5, and limiting Watson 7phi6->3phi2."""
    q = Fraction(2)
    a, b, c, d, e = Fraction(3), Fraction(5), Fraction(7), Fraction(11), Fraction(13)

    for N in range(0, 7):
        lhs = sum(
            q_poch(q ** (-N), q, j)
            * q_poch(a, q, j)
            * q_poch(b, q, j)
            / (q_poch(c, q, j) * q_poch(a * b * (q ** (1 - N)) / c, q, j) * q_poch(q, q, j))
            * (q ** j)
            for j in range(N + 1)
        )
        rhs = q_poch(c / a, q, N) * q_poch(c / b, q, N) / (q_poch(c, q, N) * q_poch(c / (a * b), q, N))
        assert lhs == rhs, f"q-Pfaff-Saalschutz fail at N={N}"

    for s in range(0, 7):
        lhs = sum(
            q_poch(a, q, r)
            * (1 - a * (q ** (2 * r)))
            / (1 - a)
            * q_poch(b, q, r)
            * q_poch(q ** (-s), q, r)
            / (q_poch(a * q / b, q, r) * q_poch(a * (q ** (s + 1)), q, r) * q_poch(q, q, r))
            * ((-1) ** r)
            * (q ** (r * (r - 1) // 2))
            * ((a * (q ** (s + 1)) / b) ** r)
            for r in range(s + 1)
        )
        rhs = q_poch(a * q, q, s) / q_poch(a * q / b, q, s)
        assert lhs == rhs, f"Limiting 6phi5 fail at s={s}"

    for k in range(0, 7):
        lhs = sum(
            q_poch(a, q, r)
            * (1 - a * (q ** (2 * r)))
            / (1 - a)
            * q_poch(b, q, r)
            * q_poch(d, q, r)
            * q_poch(e, q, r)
            * q_poch(q ** (-k), q, r)
            / (
                q_poch(a * q / b, q, r)
                * q_poch(a * q / d, q, r)
                * q_poch(a * q / e, q, r)
                * q_poch(a * (q ** (k + 1)), q, r)
                * q_poch(q, q, r)
            )
            * ((-1) ** r)
            * (q ** (r * (r - 1) // 2))
            * ((a * a * (q ** (k + 2)) / (b * d * e)) ** r)
            for r in range(k + 1)
        )
        rhs = (
            q_poch(a * q, q, k)
            * q_poch(a * q / (d * e), q, k)
            / (q_poch(a * q / d, q, k) * q_poch(a * q / e, q, k))
            * sum(
                q_poch(q ** (-k), q, s)
                * q_poch(d, q, s)
                * q_poch(e, q, s)
                / (q_poch(a * q / b, q, s) * q_poch(d * e * (q ** (-k)) / a, q, s) * q_poch(q, q, s))
                * (q ** s)
                for s in range(k + 1)
            )
        )
        assert lhs == rhs, f"Limiting Watson fail at k={k}"
    print("Suite 4 (q-Pfaff-Saalschutz, limiting 6phi5, limiting Watson): PASS")
    return True


def test_suite_5_cigler_variants() -> bool:
    """Verify Cigler's C(n,k) = [n,k]_q, involution cancellation, and r(n,k,3C(j,2)) = q^k [n,k]_q."""
    for q in [Fraction(2), Fraction(3)]:
        for n in range(0, 12):
            for k in range(0, n + 1):
                c_nk = sum(
                    sign(j) * (q ** (j * (3 * j - 1) // 2)) * q_binom(n, k - j, q) * q_binom(n, k + j, q)
                    for j in range(-k, k + 1)
                )
                assert c_nk == q_binom(n, k, q)

                inv_sum = sum(
                    sign(j) * (q ** (3 * j * (j - 1) // 2)) * q_binom(n, k - j, q) * q_binom(n, k + j - 1, q)
                    for j in range(-k, k + 2)
                )
                assert inv_sum == 0

                r_nk = sum(
                    sign(j) * (q ** (3 * j * (j - 1) // 2)) * q_binom(n, k - j, q) * q_binom(n + 1, k + j, q)
                    for j in range(-k - 1, k + 2)
                )
                assert r_nk == (q ** k) * q_binom(n, k, q)
    print("Suite 5 (Cigler C(n,k), j->1-j involution, r(n,k,3C(j,2)) = q^k [n,k]_q): PASS")
    return True


if __name__ == "__main__":
    ok = (
        test_suite_1_conjecture1()
        and test_suite_2_conjecture2()
        and test_suite_3_gf_telescoping()
        and test_suite_4_wz_and_watson()
        and test_suite_5_cigler_variants()
    )
    if ok:
        print("ALL 5 VERIFICATION SUITES PASSED!")
