#!/usr/bin/env python3
"""
Exact pure-integer verification script for Round 393:
Projective Proper-Split C_2^2 Exclusion and Diagonal 2-Torsion Collapse
on Composite-Composite Odd Twins A = M_- M_+ = (m-1)(m+1).

Zero floating-point arithmetic, zero third-party dependencies.
All assertions are exact integer identities and inequalities.
"""

import hashlib
import math
import sys


def sieve_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def prime_powers_spf(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        pe = 1
        while n % p == 0:
            n //= p
            pe *= p
        res.append(pe)
    return res


def is_prime_deterministic(n):
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic bases for all n < 3.317e24
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def nontrivial_splits(pps):
    """Return all unordered coprime splits (S, T) with 3 <= S < T and S*T = prod(pps)."""
    k = len(pps)
    prod = 1
    for pe in pps:
        prod *= pe
    res = []
    for mask in range(1, (1 << k) - 1):
        s = 1
        for i in range(k):
            if (mask >> i) & 1:
                s *= pps[i]
        t = prod // s
        if s < t:
            res.append((s, t))
    res.sort()
    return res


def case1_lift_ok(S, T, U, m):
    """Exact check: exists sigma in {+1, -1} with |sigma * U * (S + T) - m| <= U^2 - 1."""
    bound = U * U - 1
    return (abs(U * (S + T) - m) <= bound) or (abs(-U * (S + T) - m) <= bound)


def case2_neg_lift_ok(S, T, U, m):
    """Exact check (sigma_{M_+} = -1): exists sigma with |sigma * U * (T - S) - m| <= U^2 - 1."""
    bound = U * U - 1
    return (abs(U * (T - S) - m) <= bound) or (abs(-U * (T - S) - m) <= bound)


def case2_pos_lift_ok(S, T, U, m):
    """Exact check (sigma_{M_+} = +1): exists odd 2a+1 <= (m+2)/(S+T) and sigma with |sigma*U*(S+T-2(2a+1)) - m| <= U^2-1."""
    bound = U * U - 1
    max_k2 = (m + 2) // (S + T)
    for k2 in range(1, max_k2 + 1, 2):
        val = S + T - 2 * k2
        if abs(U * val - m) <= bound or abs(-U * val - m) <= bound:
            return True
    return False


def main():
    assertions = 0

    # 1. Pure-integer verification of Tr(D_(a,b)^dagger P_U) = 1 under dot's convention:
    #    D_(a,b)^dagger |k> = tau^{ab} omega^{-bk} |k - a>, tau = omega^{(U+1)/2}.
    #    <k| D_(a,b)^dagger P_U |k> is nonzero iff 2k = -a (mod U), i.e. k = -a*(U+1)/2 (mod U),
    #    with exponent ab*(U+1)/2 + b*k = 0 (mod U).
    for U in (3, 5, 7, 9, 11, 13, 15):
        inv2 = (U + 1) // 2
        assert (2 * inv2) % U == 1
        assertions += 1
        for a in range(U):
            k = (-a * inv2) % U
            assert (2 * k + a) % U == 0
            assertions += 1
            for b in range(U):
                exp = (a * b * inv2 + b * k) % U
                assert exp == 0
                assertions += 1

    # 2. Full census over all composite-composite odd twins A = (m-1)(m+1), 4 <= m <= 20000
    M_MAX = 20000
    spf = sieve_spf(M_MAX + 2)

    total_twins = 0
    total_E = 0
    c1_proj_killed = 0
    c1_all_killed_twins = 0
    c1_omega2_twins = 0
    c1_omega2_all_killed = 0
    c1_3q_in_range = 0

    c2_neg_proj_killed = 0
    c2_pos_proj_killed = 0
    c2_uncond_proj_killed = 0
    c2_neg_all_killed_twins = 0
    c2_uncond_all_killed_twins = 0
    c2_omega2_twins = 0
    c2_omega2_all_killed = 0
    c2_3q_in_range_ge58 = 0

    for m in range(4, M_MAX + 1):
        mm = m - 1
        mp = m + 1
        if mm % 2 == 0:
            continue
        pps_m = prime_powers_spf(mm, spf)
        pps_p = prime_powers_spf(mp, spf)
        if len(pps_m) < 2 or len(pps_p) < 2:
            continue

        total_twins += 1
        assert math.gcd(mm, mp) == 1
        assertions += 1

        splits_m = nontrivial_splits(pps_m)
        splits_p = nontrivial_splits(pps_p)

        # Verify one-sided kernel exclusion U + 1 < m for every proper divisor U of M_+ and M_-
        for U, V in splits_p:
            assert U + 1 < m and V + 1 < m
            assertions += 1
        for U, V in splits_m:
            assert U + 1 < m and V + 1 < m
            assertions += 1

        # Case I: active = M_-, passive = M_+
        all_c1_killed = True
        for S, T in splits_m:
            for U, V in splits_p:
                total_E += 1
                ok_U = case1_lift_ok(S, T, U, m)
                ok_V = case1_lift_ok(S, T, V, m)
                killed = (not ok_U) and (not ok_V)
                # Exact equivalence with Theorem 1: killed <=> S + T >= U + V
                assert killed == (S + T >= U + V)
                assertions += 1
                if killed:
                    c1_proj_killed += 1
                else:
                    all_c1_killed = False

        if all_c1_killed:
            c1_all_killed_twins += 1
            if len(pps_m) == 2:
                c1_omega2_all_killed += 1
        if len(pps_m) == 2:
            c1_omega2_twins += 1
            if 3 in pps_m:
                assert all_c1_killed, f"Case I 3q family failed at m={m}"
                assertions += 1
                c1_3q_in_range += 1

        # Case II: active = M_+, passive = M_-
        all_c2_neg_killed = True
        all_c2_uncond_killed = True
        for S, T in splits_p:
            for U, V in splits_m:
                ok_neg = case2_neg_lift_ok(S, T, U, m) or case2_neg_lift_ok(S, T, V, m)
                killed_neg = not ok_neg
                # Exact equivalence with Theorem 2 (sigma=-1): killed_neg <=> T - S >= U + V + 1
                assert killed_neg == (T - S >= U + V + 1)
                assertions += 1

                ok_pos = case2_pos_lift_ok(S, T, U, m) or case2_pos_lift_ok(S, T, V, m)
                killed_pos = not ok_pos

                if killed_neg:
                    c2_neg_proj_killed += 1
                else:
                    all_c2_neg_killed = False
                if killed_pos:
                    c2_pos_proj_killed += 1
                if killed_neg and killed_pos:
                    c2_uncond_proj_killed += 1
                else:
                    all_c2_uncond_killed = False

        if all_c2_neg_killed:
            c2_neg_all_killed_twins += 1
        if all_c2_uncond_killed:
            c2_uncond_all_killed_twins += 1
            if len(pps_p) == 2:
                c2_omega2_all_killed += 1
        if len(pps_p) == 2:
            c2_omega2_twins += 1
            if 3 in pps_p and m >= 58:
                assert all_c2_uncond_killed, f"Case II 3q family failed at m={m}"
                assertions += 1
                c2_3q_in_range_ge58 += 1

    # 3. Sharpness witness at m = 56 (A = 55 * 57 = 3135)
    assert not (19 - 3 >= 5 + 11 + 1)
    assert abs(11 * (19 - 3) - 56) == 11 * 11 - 1 == 120
    assertions += 2

    # 4. Concrete high-k unconditional collapse witnesses
    # Case I: k = 9 (2^8 = 256 -> 4)
    m_c1 = 409003594
    pps_m_c1 = [3, 136334531]
    pps_p_c1 = [5, 7, 121, 13, 17, 19, 23]
    assert is_prime_deterministic(136334531)
    assert math.prod(pps_m_c1) == m_c1 - 1
    assert math.prod(pps_p_c1) == m_c1 + 1
    splits_p_c1 = nontrivial_splits(pps_p_c1)
    assert len(splits_p_c1) == 63
    for U, V in splits_p_c1:
        assert not case1_lift_ok(3, 136334531, U, m_c1)
        assert not case1_lift_ok(3, 136334531, V, m_c1)
        assert 3 + 136334531 >= U + V
        assertions += 3
    assertions += 4

    # Case II unconditional: k = 10 (2^9 = 512 -> 4)
    m_c2 = 1375739366
    pps_m_c2 = [5, 7, 11, 13, 17, 19, 23, 37]
    pps_p_c2 = [3, 458579789]
    assert is_prime_deterministic(458579789)
    assert math.prod(pps_m_c2) == m_c2 - 1
    assert math.prod(pps_p_c2) == m_c2 + 1
    splits_m_c2 = nontrivial_splits(pps_m_c2)
    assert len(splits_m_c2) == 127
    for U, V in splits_m_c2:
        assert not case2_neg_lift_ok(3, 458579789, U, m_c2)
        assert not case2_neg_lift_ok(3, 458579789, V, m_c2)
        assert not case2_pos_lift_ok(3, 458579789, U, m_c2)
        assert not case2_pos_lift_ok(3, 458579789, V, m_c2)
        assert 458579789 - 3 >= U + V + 1
        assertions += 5
    assertions += 4

    # 5. Pin exact census totals
    assert total_twins == 5744
    assert total_E == 17520
    assert c1_proj_killed == 8751
    assert c1_all_killed_twins == 1690
    assert c1_omega2_twins == 3781
    assert c1_omega2_all_killed == 1426
    assert c1_3q_in_range == 620
    assert c2_neg_proj_killed == 7907
    assert c2_pos_proj_killed == 8062
    assert c2_uncond_proj_killed == 7907
    assert c2_neg_all_killed_twins == 1458
    assert c2_uncond_all_killed_twins == 1458
    assert c2_omega2_twins == 3785
    assert c2_omega2_all_killed == 1338
    assert c2_3q_in_range_ge58 == 599
    assertions += 15

    lines = [
        "ROUND 393 EXACT VERIFICATION: PASS",
        f"Exact integer assertions passed: {assertions}",
        f"Composite-composite odd twins (4 <= m <= 20000): {total_twins}",
        f"Distinct projective proper-split C2^2 subgroups E: {total_E}",
        f"Case I projective exclusions (S+T >= U+V): {c1_proj_killed}/{total_E}",
        f"Case I twins with ALL proper splits excluded: {c1_all_killed_twins}/{total_twins}",
        f"Case I omega(M_-)=2 twins collapsed to |Z_2(H)| | 4: {c1_omega2_all_killed}/{c1_omega2_twins}",
        f"Case I explicit M_-=3q family in range (0 exceptions): {c1_3q_in_range}",
        f"Case II (sigma=-1) projective exclusions (T-S >= U+V+1): {c2_neg_proj_killed}/{total_E}",
        f"Case II (sigma=+1) projective exclusions: {c2_pos_proj_killed}/{total_E}",
        f"Case II UNCONDITIONAL projective exclusions: {c2_uncond_proj_killed}/{total_E}",
        f"Case II UNCONDITIONAL twins with ALL proper splits excluded: {c2_uncond_all_killed_twins}/{total_twins}",
        f"Case II UNCONDITIONAL omega(M_+)=2 twins collapsed to |Z_2(H)| | 4: {c2_omega2_all_killed}/{c2_omega2_twins}",
        f"Case II UNCONDITIONAL explicit M_+=3q (m >= 58) family in range (0 exceptions): {c2_3q_in_range_ge58}",
        f"Sharpness witness m=56 (A=55*57=3135): |11*(19-3)-56| = 120 = 11^2 - 1",
        f"High-k Case I witness: m={m_c1}, k=9 (2^8=256 -> 4), 63/63 proper splits excluded",
        f"High-k Case II witness: m={m_c2}, k=10 (2^9=512 -> 4), 127/127 proper splits excluded",
    ]
    report = "\n".join(lines) + "\n"
    sys.stdout.write(report)


if __name__ == "__main__":
    main()
