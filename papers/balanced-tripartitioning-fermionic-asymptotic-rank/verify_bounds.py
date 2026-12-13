#!/usr/bin/env python3
"""
Independent 50-digit and exact combinatorial verification suite for:
  "Unconditional Super-Dimensional Asymptotic Rank of Balanced Tripartitioning
   Tensors and Tripartite Fermionic Slater States"
"""

from itertools import combinations
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 50


def sgn_perm(seq):
    inv = 0
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                inv += 1
    return -1 if inv % 2 else 1


def H(probs):
    total = sum(probs)
    assert abs(total - 1) < mp.mpf("1e-45"), f"Probabilities sum to {total}"
    for p in probs:
        assert p >= 0, f"Negative probability {p}"
    return -sum(p * mp.log(p, 2) for p in probs if p > 0)


def check_sign_factorization():
    count = 0
    for A in combinations(range(6), 2):
        rem = [x for x in range(6) if x not in A]
        for B in combinations(rem, 2):
            C = tuple(x for x in rem if x not in B)
            actual = sgn_perm(A + B + C)
            a = [sum(1 for x in A if x // 2 == r) for r in range(3)]
            b = [sum(1 for x in B if x // 2 == r) for r in range(3)]
            c = [sum(1 for x in C if x // 2 == r) for r in range(3)]
            inter = 1
            for r in range(3):
                for t in range(r + 1, 3):
                    if (b[r] * a[t]) % 2:
                        inter *= -1
                    if (c[r] * (a[t] + b[t])) % 2:
                        inter *= -1
            intra = 1
            for r in range(3):
                Ar = [x for x in A if x // 2 == r]
                Br = [x for x in B if x // 2 == r]
                Cr = [x for x in C if x // 2 == r]
                intra *= sgn_perm(Ar + Br + Cr)
            assert actual == inter * intra
            count += 1
    assert count == 90

    count211 = 0
    for A in combinations(range(4), 2):
        rem = [x for x in range(4) if x not in A]
        for B in combinations(rem, 1):
            C = tuple(x for x in rem if x not in B)
            actual = sgn_perm(A + B + C)
            a = [sum(1 for x in A if x // 2 == r) for r in range(2)]
            b = [sum(1 for x in B if x // 2 == r) for r in range(2)]
            c = [sum(1 for x in C if x // 2 == r) for r in range(2)]
            inter = (-1) ** (b[0] * a[1] + c[0] * (a[1] + b[1]))
            intra = 1
            for r in range(2):
                Ar = [x for x in A if x // 2 == r]
                Br = [x for x in B if x // 2 == r]
                Cr = [x for x in C if x // 2 == r]
                intra *= sgn_perm(Ar + Br + Cr)
            assert actual == inter * intra
            count211 += 1
    assert count211 == 12

    tested = 0
    for idx, A in enumerate(combinations(range(12), 4)):
        if idx % 17 != 0:
            continue
        rem = [x for x in range(12) if x not in A]
        for jdx, B in enumerate(combinations(rem, 4)):
            if jdx % 19 != 0:
                continue
            C = tuple(x for x in rem if x not in B)
            actual = sgn_perm(A + B + C)
            a = [sum(1 for x in A if x // 4 == r) for r in range(3)]
            b = [sum(1 for x in B if x // 4 == r) for r in range(3)]
            c = [sum(1 for x in C if x // 4 == r) for r in range(3)]
            inter = 1
            for r in range(3):
                for t in range(r + 1, 3):
                    if (b[r] * a[t] + c[r] * (a[t] + b[t])) % 2:
                        inter *= -1
            intra = 1
            for r in range(3):
                Ar = [x for x in A if x // 4 == r]
                Br = [x for x in B if x // 4 == r]
                Cr = [x for x in C if x // 4 == r]
                intra *= sgn_perm(Ar + Br + Cr)
            assert actual == inter * intra
            tested += 1
    assert tested > 100
    print(f"[PASS] Check 1: Grassmann sign factorization verified (90 m=2, 12 T_211, {tested} m=4 tripartitions)")


def check_s2_and_omega2():
    H13 = H([mp.mpf(1) / 3, mp.mpf(2) / 3])
    v_w2 = H([mp.mpf(1) / 9, mp.mpf(4) / 9, mp.mpf(4) / 9]) + (mp.mpf(2) / 3) * (mp.mpf(2) / 3)
    base_m_w2 = mp.power(2, mp.mpf(3) / 2 * v_w2)
    assert abs(base_m_w2 - mp.mpf(27) / 4) < mp.mpf("1e-47")

    A = 1 - mp.power(2, -mp.mpf(1) / 4)
    x2 = (3 - mp.sqrt(9 - 8 * A)) / (2 * A)
    p1 = (1 - x2) / 3
    p2 = x2 / 3
    Pa = [2 * p1 + p2, 2 * p2, p1]
    assert abs(sum(i * Pa[i] for i in range(3)) - mp.mpf(2) / 3) < mp.mpf("1e-47")
    val_block = H(Pa) + (mp.mpf(9) / 4) * p2
    c2 = val_block / 2
    sigma2 = c2 / H13
    assert sigma2 > mp.mpf("1.0308276844")
    print(f"[PASS] Check 2: s=2 omega=2 exact 27/4; omega=9/4 -> c_2={mp.nstr(c2, 15)}, sigma_2={mp.nstr(sigma2, 15)}")
    return H13


def check_s4(H13):
    al_star = mp.findroot(lambda a: H([a / 2, a / 2, 1 - a]) - 1, mp.mpf("0.227"))
    assert abs(H([al_star / 2, al_star / 2, 1 - al_star]) - 1) < mp.mpf("1e-48")
    v_211 = 1 + (mp.mpf(3) / 4) * (2 - al_star)

    def eqs(p4, p31, p22):
        p211 = (1 - 3 * p4 - 6 * p31 - 3 * p22) / 3
        P0 = 2 * p4 + 2 * p31 + p22
        P1 = 2 * p31 + 2 * p211
        P2 = 2 * p22 + p211
        P3 = 2 * p31
        P4 = p4
        e1 = -2 * mp.log(P0, 2) + 2 * mp.log(P1, 2) + mp.log(P2, 2) - mp.log(P4, 2) - 3 * v_211
        e2 = -2 * mp.log(P0, 2) + 2 * mp.log(P1, 2) + 2 * mp.log(P2, 2) - 2 * mp.log(P3, 2) + 9 - 6 * v_211
        e3 = -mp.log(P0, 2) + 2 * mp.log(P1, 2) - mp.log(P2, 2) + (mp.mpf(9) / 4) * mp.log(6, 2) - 3 * v_211
        return (e1, e2, e3)

    p4, p31, p22 = mp.findroot(eqs, (mp.mpf("0.0083"), mp.mpf("0.0508"), mp.mpf("0.0856")))
    res = [abs(e) for e in eqs(p4, p31, p22)]
    assert max(res) < mp.mpf("1e-47")

    p211 = (1 - 3 * p4 - 6 * p31 - 3 * p22) / 3
    Pa = [2 * p4 + 2 * p31 + p22, 2 * p31 + 2 * p211, 2 * p22 + p211, 2 * p31, p4]
    assert abs(Pa[4] - p4) < mp.mpf("1e-48")
    assert abs(Pa[3] / 2 - p31) < mp.mpf("1e-48")
    assert abs((Pa[1] - Pa[3]) / 2 - p211) < mp.mpf("1e-48")
    assert abs((Pa[2] - p211) / 2 - p22) < mp.mpf("1e-48")
    assert abs(sum(i * Pa[i] for i in range(5)) - mp.mpf(4) / 3) < mp.mpf("1e-48")

    val_block = H(Pa) + 9 * p31 + (mp.mpf(9) / 4) * mp.log(6, 2) * p22 + 3 * p211 * v_211
    c4 = val_block / 4
    sigma4 = c4 / H13
    gap_closed = (sigma4 - 1) / (1 / H13 - 1)
    assert sigma4 > mp.mpf("1.0434379")
    print(f"[PASS] Check 3: s=4 50-digit optimum -> c_4={mp.nstr(c4, 15)}, sigma_4={mp.nstr(sigma4, 15)}, gap={mp.nstr(gap_closed*100, 6)}%")

    rp4 = Fraction(83, 10000)
    rp31 = Fraction(509, 10000)
    rp22 = Fraction(857, 10000)
    rp211 = (Fraction(1) - 3 * rp4 - 6 * rp31 - 3 * rp22) / 3
    assert rp211 > 0
    ral = Fraction(2271, 10000)
    Ha_rat = H([mp.mpf(ral.numerator) / (2 * ral.denominator),
                mp.mpf(ral.numerator) / (2 * ral.denominator),
                1 - mp.mpf(ral.numerator) / ral.denominator])
    assert Ha_rat > 1
    rv211 = 1 + (mp.mpf(3) / 4) * (2 - mp.mpf(ral.numerator) / ral.denominator)
    rPa = [mp.mpf(x.numerator) / x.denominator for x in [
        2 * rp4 + 2 * rp31 + rp22,
        2 * rp31 + 2 * rp211,
        2 * rp22 + rp211,
        2 * rp31,
        rp4,
    ]]
    rc4 = (H(rPa) + 9 * mp.mpf(rp31.numerator) / rp31.denominator
           + (mp.mpf(9) / 4) * mp.log(6, 2) * mp.mpf(rp22.numerator) / rp22.denominator
           + 3 * mp.mpf(rp211.numerator) / rp211.denominator * rv211) / 4
    rsigma4 = rc4 / H13
    assert rsigma4 > mp.mpf("1.043437")
    print(f"[PASS] Check 4: Explicit rational witness -> c_4={mp.nstr(rc4, 12)}, sigma_4={mp.nstr(rsigma4, 12)} > 1.043437")

    v211_w2 = 1 + (mp.mpf(2) / 3) * (2 - al_star)
    c4_w2 = (H(Pa) + (mp.mpf(2) / 3) * (6 * p31 * 2 + 3 * p22 * mp.log(6, 2)) + 3 * p211 * v211_w2) / 4
    assert c4_w2 / H13 < 1
    print(f"[PASS] Check 5: s=4 at omega=2 gives sigma={mp.nstr(c4_w2 / H13, 10)} < 1 (ARC-consistent)")


if __name__ == "__main__":
    check_sign_factorization()
    H13 = check_s2_and_omega2()
    check_s4(H13)
    print("\nALL 5/5 VERIFICATION CHECKS PASSED.")
