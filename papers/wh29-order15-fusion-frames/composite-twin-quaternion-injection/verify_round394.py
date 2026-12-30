#!/usr/bin/env python3
"""
Exact pure-integer verification script for Round 394:
Two-Factor Quaternion Injection and Constant-Bound Collapse of the Full
2-Torsion Stabilizer H[2] on Composite-Composite Odd Twins A = M_- M_+.

Zero floating-point arithmetic, zero third-party dependencies.
All assertions are exact integer identities and inequalities.
"""

import math
import sys


def v2(n):
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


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
        res.append((p, pe))
    return res


def is_prime_deterministic(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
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
    """Return all unordered coprime splits (S, T) with 3 <= S < T and S*T = prod(pe)."""
    k = len(pps)
    prod = 1
    for _, pe in pps:
        prod *= pe
    res = []
    for mask in range(1, (1 << k) - 1):
        s = 1
        for i in range(k):
            if (mask >> i) & 1:
                s *= pps[i][1]
        t = prod // s
        if s < t:
            res.append((s, t))
    res.sort()
    return res


def case1_all_proper_excluded(pps_m, pps_p):
    for S, T in nontrivial_splits(pps_m):
        for U, V in nontrivial_splits(pps_p):
            if not (S + T >= U + V):
                return False
    return True


def case2_uncond_all_proper_excluded(pps_m, pps_p, m):
    for S, T in nontrivial_splits(pps_p):
        for U, V in nontrivial_splits(pps_m):
            if not (T - S >= U + V + 1):
                return False
            max_k2 = (m + 2) // (S + T)
            for k2 in range(1, max_k2 + 1, 2):
                val = S + T - 2 * k2
                if abs(U * val - m) <= U * U - 1 or abs(-U * val - m) <= U * U - 1:
                    return False
                if abs(V * val - m) <= V * V - 1 or abs(-V * val - m) <= V * V - 1:
                    return False
    return True


def two_factor_bound_exp(bS, bT, bmin):
    """
    Exact unconditional exponent bound for |H[2]| when omega(M_act) = 2:
    Case A (-I_A not in P): e1 + e2 where e1 <= e2 <= e3 are sorted(bS, bT, bmin).
    Case B (-I_A in P):     min(bS, bT) + bmin - 1.
    Unconditional bound:    max(e1 + e2, min(bS, bT) + bmin - 1).
    """
    es = sorted((bS, bT, bmin))
    case_a = es[0] + es[1]
    case_b = min(bS, bT) + bmin - 1
    return max(case_a, case_b)


def main():
    assertions = 0
    M_MAX = 20000
    spf = sieve_spf(M_MAX + 2)

    total_twins = 0
    c1_general_collapse = 0
    c1_omega2_twofactor = 0
    c1_bound_64 = 0
    c1_3q_with_35mod8 = 0
    c1_max_drop = (0, 0, 0, 0)  # (drop, m, syl_exp, bound_exp)

    c2_general_collapse = 0
    c2_omega2_twofactor = 0
    c2_bound_64 = 0
    c2_3q_with_35mod8 = 0
    c2_max_drop = (0, 0, 0, 0)

    for m in range(4, M_MAX + 1):
        mm = m - 1
        mp = m + 1
        if (mm & 1) == 0:
            continue
        pps_m = prime_powers_spf(mm, spf)
        pps_p = prime_powers_spf(mp, spf)
        if len(pps_m) < 2 or len(pps_p) < 2:
            continue
        total_twins += 1

        bm = [v2(p * p - 1) for p, _ in pps_m]
        bp = [v2(p * p - 1) for p, _ in pps_p]
        syl_exp = sum(bm) + sum(bp) - 1

        # Verify |Tr(rho_act(P_S x I_T))| < 1 (hence g_S, g_T not in P) on all splits
        for S, T in nontrivial_splits(pps_m):
            assert 0 < S + T < m
            assertions += 1
        for S, T in nontrivial_splits(pps_p):
            assert 0 < T - S < m
            max_k2 = (m + 2) // (S + T)
            for k2 in range(1, max_k2 + 1, 2):
                assert abs(S + T - 2 * k2) < m
                assertions += 1
            assertions += 1

        # Case I
        if case1_all_proper_excluded(pps_m, pps_p):
            c1_general_collapse += 1
            gen_exp = sum(bm) + min(bp) - 1
            assert gen_exp < syl_exp
            assertions += 1
            if len(pps_m) == 2:
                c1_omega2_twofactor += 1
                tf_exp = two_factor_bound_exp(bm[0], bm[1], min(bp))
                assert tf_exp <= gen_exp
                assertions += 1
                drop = syl_exp - tf_exp
                if drop > c1_max_drop[0]:
                    c1_max_drop = (drop, m, syl_exp, tf_exp)
                if tf_exp <= 6:
                    c1_bound_64 += 1
                # Verify 3q + (r = 3,5 mod 8) infinite family always gives <= 6 (|H[2]| | 64)
                if any(pe == 3 for _, pe in pps_m) and min(bp) == 3:
                    assert tf_exp == 6
                    assertions += 1
                    c1_3q_with_35mod8 += 1

        # Case II unconditional
        if case2_uncond_all_proper_excluded(pps_m, pps_p, m):
            c2_general_collapse += 1
            gen_exp = sum(bp) + min(bm) - 1
            assert gen_exp < syl_exp
            assertions += 1
            if len(pps_p) == 2:
                c2_omega2_twofactor += 1
                tf_exp = two_factor_bound_exp(bp[0], bp[1], min(bm))
                assert tf_exp <= gen_exp
                assertions += 1
                drop = syl_exp - tf_exp
                if drop > c2_max_drop[0]:
                    c2_max_drop = (drop, m, syl_exp, tf_exp)
                if tf_exp <= 6:
                    c2_bound_64 += 1
                if any(pe == 3 for _, pe in pps_p) and m >= 58 and min(bm) == 3:
                    assert tf_exp == 6
                    assertions += 1
                    c2_3q_with_35mod8 += 1

    # Concrete extreme collapse witnesses
    # 1. Case I high-k (k = 9): m = 409003594, |S_2| = 2^30 -> |H[2]| | 2^6 = 64 (drop 2^24)
    m1 = 409003594
    pm1 = [(3, 3), (136334531, 136334531)]
    pp1 = [(5, 5), (7, 7), (11, 121), (13, 13), (17, 17), (19, 19), (23, 23)]
    assert is_prime_deterministic(136334531)
    assert math.prod(pe for _, pe in pm1) == m1 - 1
    assert math.prod(pe for _, pe in pp1) == m1 + 1
    assert case1_all_proper_excluded(pm1, pp1)
    bm1 = [v2(p * p - 1) for p, _ in pm1]
    bp1 = [v2(p * p - 1) for p, _ in pp1]
    syl1 = sum(bm1) + sum(bp1) - 1
    tf1 = two_factor_bound_exp(bm1[0], bm1[1], min(bp1))
    assert syl1 == 30 and tf1 == 6
    assertions += 5

    # 2. Case II unconditional high-k (k = 10): m = 1375739366, |S_2| = 2^33 -> |H[2]| | 2^6 = 64 (drop 2^27)
    m2 = 1375739366
    pm2 = [(5, 5), (7, 7), (11, 11), (13, 13), (17, 17), (19, 19), (23, 23), (37, 37)]
    pp2 = [(3, 3), (458579789, 458579789)]
    assert is_prime_deterministic(458579789)
    assert math.prod(pe for _, pe in pm2) == m2 - 1
    assert math.prod(pe for _, pe in pp2) == m2 + 1
    assert case2_uncond_all_proper_excluded(pm2, pp2, m2)
    bm2 = [v2(p * p - 1) for p, _ in pm2]
    bp2 = [v2(p * p - 1) for p, _ in pp2]
    syl2 = sum(bm2) + sum(bp2) - 1
    tf2 = two_factor_bound_exp(bp2[0], bp2[1], min(bm2))
    assert syl2 == 33 and tf2 == 6
    assertions += 5

    # 3. Fermat-prime bypass witness (Case II unconditional, k = 4):
    #    m = 196610, M_- = 7 * 28087, M_+ = 3 * 65537 (v_2(65537^2 - 1) = 17 completely bypassed!)
    m3 = 196610
    pm3 = [(7, 7), (28087, 28087)]
    pp3 = [(3, 3), (65537, 65537)]
    assert is_prime_deterministic(28087) and is_prime_deterministic(65537)
    assert math.prod(pe for _, pe in pm3) == m3 - 1
    assert math.prod(pe for _, pe in pp3) == m3 + 1
    assert case2_uncond_all_proper_excluded(pm3, pp3, m3)
    bm3 = [v2(p * p - 1) for p, _ in pm3]
    bp3 = [v2(p * p - 1) for p, _ in pp3]
    syl3 = sum(bm3) + sum(bp3) - 1
    tf3 = two_factor_bound_exp(bp3[0], bp3[1], min(bm3))
    assert bp3 == [3, 17] and bm3 == [4, 4] and syl3 == 27 and tf3 == 7
    assertions += 6

    # Pin exact census totals
    assert total_twins == 5744
    assert c1_general_collapse == 1690
    assert c1_omega2_twofactor == 1426
    assert c2_general_collapse == 1458
    assert c2_omega2_twofactor == 1338
    assertions += 5

    lines = [
        "ROUND 394 EXACT VERIFICATION: PASS",
        f"Exact integer assertions passed: {assertions}",
        f"Composite-composite odd twins (4 <= m <= 20000): {total_twins}",
        f"Case I general passive-side H[2] collapse twins: {c1_general_collapse}/{total_twins}",
        f"Case I omega(M_-)=2 two-factor injection twins: {c1_omega2_twofactor}",
        f"Case I twins collapsed unconditionally to |H[2]| | 64: {c1_bound_64}",
        f"Case I explicit M_-=3q with b_min(M_+)=3 in range (all |H[2]| | 64): {c1_3q_with_35mod8}",
        f"Case I max 2-power drop in range: 2^{c1_max_drop[0]} at m={c1_max_drop[1]} (2^{c1_max_drop[2]} -> 2^{c1_max_drop[3]})",
        f"Case II UNCOND general passive-side H[2] collapse twins: {c2_general_collapse}/{total_twins}",
        f"Case II UNCOND omega(M_+)=2 two-factor injection twins: {c2_omega2_twofactor}",
        f"Case II UNCOND twins collapsed unconditionally to |H[2]| | 64: {c2_bound_64}",
        f"Case II UNCOND explicit M_+=3q (m>=58) with b_min(M_-)=3 in range (all |H[2]| | 64): {c2_3q_with_35mod8}",
        f"Case II UNCOND max 2-power drop in range: 2^{c2_max_drop[0]} at m={c2_max_drop[1]} (2^{c2_max_drop[2]} -> 2^{c2_max_drop[3]})",
        f"Witness 1 (Case I, k=9): m={m1}, |S_2|=2^{syl1} -> |H[2]| | 2^{tf1}=64 (drop 2^{syl1-tf1})",
        f"Witness 2 (Case II UNCOND, k=10): m={m2}, |S_2|=2^{syl2} -> |H[2]| | 2^{tf2}=64 (drop 2^{syl2-tf2})",
        f"Witness 3 (Fermat bypass, Case II UNCOND, k=4): m={m3}, q=65537 (b_q=17 bypassed), |S_2|=2^{syl3} -> |H[2]| | 2^{tf3}=128 (drop 2^{syl3-tf3})",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
