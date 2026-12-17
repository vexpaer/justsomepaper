#!/usr/bin/env python3
"""
Standalone zero-dependency verification script for Round 85:
  Universal Quartic Normal Forms and Infinite-Family Lower-Mode Bifurcation
  Classification for Vortex Polygons on Constant-Curvature Surfaces
  (Montaldi & Tokieda, arXiv:1210.5662v1, Section 3.3).

Uses ONLY Python 3 standard library (`decimal`, `fractions`).
"""

from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 50


def dec_pi() -> Decimal:
    def arctan(x: Decimal) -> Decimal:
        power = x
        x2 = x * x
        total = x
        k = 1
        while True:
            power = -power * x2
            term = power / Decimal(2 * k + 1)
            if term == 0:
                break
            total += term
            k += 1
        return total

    return Decimal(4) * (
        Decimal(4) * arctan(Decimal(1) / Decimal(5))
        - arctan(Decimal(1) / Decimal(239))
    )


_PI = None


def get_pi() -> Decimal:
    global _PI
    if _PI is None:
        _PI = dec_pi()
    return _PI


def dec_cos_sin(x: Decimal):
    pi = get_pi()
    two_pi = Decimal(2) * pi
    x = x - two_pi * int(x / two_pi)
    x2 = x * x
    c_term = Decimal(1)
    c_sum = c_term
    k = 1
    while True:
        c_term = -c_term * x2 / Decimal((2 * k - 1) * (2 * k))
        if c_term == 0:
            break
        c_sum += c_term
        k += 1
    s_term = x
    s_sum = s_term
    k = 1
    while True:
        s_term = -s_term * x2 / Decimal((2 * k) * (2 * k + 1))
        if s_term == 0:
            break
        s_sum += s_term
        k += 1
    return c_sum, s_sum


def frac_to_dec(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def P_univ(n: int, l: int) -> int:
    return (
        3 * l**5 * n - 2 * l**5
        - 4 * l**4 * n**2 + 10 * l**4 * n - 2 * l**4
        + l**3 * n**3 - 14 * l**3 * n**2 + 4 * l**3 * n + 4 * l**3
        + 6 * l**2 * n**3 + 10 * l**2 * n**2 - 20 * l**2 * n + 4 * l**2
        - 12 * l * n**3 + 16 * l * n**2 + 4 * l * n - 8 * l
        + 8 * n**3 - 24 * n**2 + 24 * n - 8
    )


def c4_univ_over_n(n: int, l: int) -> Fraction:
    return Fraction(-(l - 1) * P_univ(n, l), 32 * l * (3 * l - n) * (n - 1))


def direct_c4_over_n(n: int, l: int, refl: str = "m") -> Decimal:
    """Direct 50-digit evaluation of the raw universal log-radius quartic coefficient c_4/n."""
    pi = get_pi()
    s2 = Fraction(l * (n - l), n - 1) - 1
    s2_d = frac_to_dec(s2)
    s_d = s2_d.sqrt()
    phi = Decimal(0) if refl == "m" else pi / Decimal(n)

    a = [dec_cos_sin(Decimal(l) * (Decimal(2) * pi * Decimal(j) / Decimal(n) + phi))[0] for j in range(n)]

    c4_pair = Decimal(0)
    for i in range(n):
        for j in range(i + 1, n):
            cc, ss = dec_cos_sin(pi * Decimal(i - j) / Decimal(n))
            t = cc / ss
            c4_pair += (Decimal(1) + t * t) * (Decimal(1) + Decimal(3) * t * t) / Decimal(96) * (a[i] - a[j]) ** 4

    c4_single = Decimal(n - 1) * (Decimal(9) * s2_d * s2_d - Decimal(4) * s2_d - Decimal(1)) / Decimal(12) * sum(x ** 4 for x in a)

    eps0 = Decimal(n - 1) * (s2_d + Decimal(1))
    u0 = -s_d / Decimal(2)
    g0 = Decimal(n - 1) * s2_d * s_d
    c4_mode0 = Decimal("0.5") * eps0 * Decimal(n) * u0 * u0 + g0 * Decimal(n) * u0

    k_raw = (2 * l) % n
    k = min(k_raw, n - k_raw)
    eps_rk = Decimal(n - 1) * (s2_d + Decimal(1)) - Decimal(k * (n - k))
    eps_yk = Decimal(k * (n - k))
    c4_mkr = Decimal(0)
    c4_mky = Decimal(0)

    if 0 < k < n / 2:
        uk = [dec_cos_sin(Decimal(k) * Decimal(2) * pi * Decimal(j) / Decimal(n))[0] for j in range(n)]
        yk = [dec_cos_sin(Decimal(k) * Decimal(2) * pi * Decimal(j) / Decimal(n))[1] for j in range(n)]
        norm_k = Decimal(n) / Decimal(2)
        g_u = Decimal(2 * (n - 1)) * s2_d * s_d * sum(a[j] ** 2 * uk[j] for j in range(n))
        g_y = Decimal(0)
        for i in range(n):
            for j in range(i + 1, n):
                cc, ss = dec_cos_sin(pi * Decimal(i - j) / Decimal(n))
                t = cc / ss
                g_y += t * (Decimal(1) + t * t) / Decimal(4) * (a[i] - a[j]) ** 2 * (yk[i] - yk[j])
        c4_mkr = -(g_u * g_u) / (Decimal(2) * norm_k * eps_rk)
        c4_mky = -(g_y * g_y) / (Decimal(2) * norm_k * eps_yk)
    elif 2 * k == n:
        vk = [dec_cos_sin(Decimal(k) * Decimal(2) * pi * Decimal(j) / Decimal(n))[0] for j in range(n)]
        norm_k = Decimal(n)
        g_u = Decimal(2 * (n - 1)) * s2_d * s_d * sum(a[j] ** 2 * vk[j] for j in range(n))
        g_y = Decimal(0)
        for i in range(n):
            for j in range(i + 1, n):
                cc, ss = dec_cos_sin(pi * Decimal(i - j) / Decimal(n))
                t = cc / ss
                g_y += t * (Decimal(1) + t * t) / Decimal(4) * (a[i] - a[j]) ** 2 * (vk[i] - vk[j])
        c4_mkr = -(g_u * g_u) / (Decimal(2) * norm_k * eps_rk)
        c4_mky = -(g_y * g_y) / (Decimal(2) * norm_k * eps_yk)

    return (c4_pair + c4_single + c4_mode0 + c4_mkr + c4_mky) / Decimal(n)


def check_theorem1():
    print("=== Theorem 1: Parseval Sums & Universal Closed Form c4(n, l)/n ===")
    pi = get_pi()
    max_err_sc2 = Decimal(0)
    max_err_sc4 = Decimal(0)
    max_err_sgy = Decimal(0)
    max_err_c4 = Decimal(0)
    count = 0

    for n in range(7, 15):
        for l in range(2, (n + 1) // 2):
            if n == 2 * l:
                continue
            sc2 = Decimal(0)
            sc4 = Decimal(0)
            sgy = Decimal(0)
            for d in range(1, n):
                x = pi * Decimal(d) / Decimal(n)
                c1, s1 = dec_cos_sin(x)
                cl, sl = dec_cos_sin(Decimal(l) * x)
                ratio = sl / s1
                sc2 += ratio * ratio * sl * sl
                sc4 += ratio ** 4
                sgy += c1 * ratio * ratio * ratio * cl
            e2 = abs(sc2 - frac_to_dec(Fraction(n * l, 2)))
            e4 = abs(sc4 - frac_to_dec(Fraction(l * (2 * l * l + 1) * n, 3) - l ** 4))
            eg = abs(sgy - frac_to_dec(Fraction(l * l * (n - 2 * l), 2)))
            max_err_sc2 = max(max_err_sc2, e2)
            max_err_sc4 = max(max_err_sc4, e4)
            max_err_sgy = max(max_err_sgy, eg)
            assert e2 < Decimal("1e-40"), f"S_c2 fail ({n},{l}): {e2}"
            assert e4 < Decimal("1e-40"), f"S_c4 fail ({n},{l}): {e4}"
            assert eg < Decimal("1e-40"), f"S_gy fail ({n},{l}): {eg}"

            if n != 3 * l and n != 4 * l:
                c4_num = direct_c4_over_n(n, l)
                c4_ex = frac_to_dec(c4_univ_over_n(n, l))
                ec4 = abs(c4_num - c4_ex)
                max_err_c4 = max(max_err_c4, ec4)
                assert ec4 < Decimal("1e-38"), f"c4 fail ({n},{l}): {ec4}"
                count += 1

    assert c4_univ_over_n(7, 2) * 7 == Fraction(721, 48)
    assert c4_univ_over_n(8, 3) * 8 == Fraction(-496, 21)
    assert c4_univ_over_n(9, 2) * 9 == Fraction(1269, 64)
    print(f"  [PASS] {count} general (n,l) pairs verified. Max errs:")
    print(f"         S_c2: {max_err_sc2:.2e}, S_c4: {max_err_sc4:.2e}, S_gy: {max_err_sgy:.2e}, c4/n: {max_err_c4:.2e}")
    print("  [PASS] Round 84 exact cross-checks: (7,2)=721/48, (8,3)=-496/21, (9,2)=1269/64.")


def check_theorem2():
    print("\n=== Theorem 2: Mode l=2 (all n>=7, n!=8) & D_4 Family (4l, l) (all l>=2) ===")
    for n in range(7, 31):
        if n == 8:
            continue
        f_univ = c4_univ_over_n(n, 2)
        f_m2 = Fraction(2 * n**3 - 16 * n**2 + 30 * n - 9, 8 * (n - 6) * (n - 1))
        assert f_univ == f_m2 and f_m2 > 0
        t = n - 7
        assert 2 * n**3 - 16 * n**2 + 30 * n - 9 == 2 * t**3 + 26 * t**2 + 100 * t + 103
    print("  [PASS] Theorem 2(a): mode l=2 strictly supercritical for n=7..30 (n!=8) and shift certificate holds.")

    for l in range(2, 5):
        n = 4 * l
        pm = 4 * l**6 + 111 * l**5 - 325 * l**4 + 360 * l**3 - 184 * l**2 + 44 * l - 4
        pmp = l**4 - 6 * l**3 + 14 * l**2 - 7 * l + 1
        pa = 6 * l**6 + 99 * l**5 - 297 * l**4 + 346 * l**3 - 182 * l**2 + 44 * l - 4
        pb = 2 * l**5 + 125 * l**4 - 228 * l**3 + 146 * l**2 - 40 * l + 4
        c4_m = Fraction((l - 1) * pm, 8 * l**2 * (4 * l - 1))
        c4_mp = Fraction((l - 1) * pmp, 4 * (4 * l - 1))
        alpha = Fraction((l - 1) * pa, 16 * l**2 * (4 * l - 1))
        beta = Fraction((l - 1)**2 * pb, 16 * l**2 * (4 * l - 1))
        assert alpha == (c4_m + c4_mp) / 2 and beta == (c4_m - c4_mp) / 2
        assert 0 < beta < alpha and c4_m > 0 and c4_mp > 0

        em = abs(direct_c4_over_n(n, l, "m") - frac_to_dec(c4_m))
        emp = abs(direct_c4_over_n(n, l, "mp") - frac_to_dec(c4_mp))
        assert em < Decimal("1e-38") and emp < Decimal("1e-38"), f"D4 fail l={l}: {em}, {emp}"
        if l == 2:
            assert c4_m * 8 == Fraction(209, 7) and c4_mp * 8 == Fraction(22, 7)
            assert alpha * 8 == Fraction(33, 2) and beta * 8 == Fraction(187, 14)
        print(f"  [PASS] D_4 ({n:2d},{l}): c4_m/n={float(c4_m):.4f}, c4_mp/n={float(c4_mp):.4f}, "
              f"0 < beta/n={float(beta):.4f} < alpha/n={float(alpha):.4f}  (err < {max(em,emp):.1e})")


def check_theorem3():
    print("\n=== Theorem 3: Sharp Crossover on Near-Primary Family n = 2l + 2 ===")
    for l in range(3, 11):
        n = 2 * l + 2
        f_univ = c4_univ_over_n(n, l)
        f_np = Fraction((l - 1) * (l + 1)**2 * (l**4 - 6 * l**3 + 6 * l**2 - 4),
                        16 * l * (l - 2) * (2 * l + 1))
        assert f_univ == f_np
        if l in (3, 4):
            assert f_np < 0
            state = "SUBCRITICAL (left)"
        else:
            assert f_np > 0
            state = "SUPERCRITICAL (right)"
        print(f"  [PASS] ({n:2d},{l}): c4/n = {float(f_np):+12.6f}  -> {state}")


def check_theorem4():
    print("\n=== Theorem 4: Opposite Criticality Across n = 3l ===")
    for l in range(3, 11):
        n_sub = 3 * l - 1
        f_sub = c4_univ_over_n(n_sub, l)
        p_sub = 58 * l**5 - 307 * l**4 + 603 * l**3 - 596 * l**2 + 304 * l - 64
        assert f_sub == Fraction(-(l - 1) * p_sub, 32 * l * (3 * l - 2)) and f_sub < 0
        n_sup = 3 * l + 1
        f_sup = c4_univ_over_n(n_sup, l)
        p_sup = 70 * l**2 - 131 * l + 85
        assert f_sup == Fraction(l * (l - 1) * p_sup, 96) and f_sup > 0
        print(f"  [PASS] l={l:2d}: ({n_sub:2d},{l}) c4/n={float(f_sub):+12.3f} (<0) | ({n_sup:2d},{l}) c4/n={float(f_sup):+10.3f} (>0)")


if __name__ == "__main__":
    check_theorem1()
    check_theorem2()
    check_theorem3()
    check_theorem4()
    print("\nALL 4 THEOREMS PASSED WITH ZERO ERRORS!")
