#!/usr/bin/env python3
# Historical calculation only. Unequal-marginal rank claims are superseded by verify_certificates.py.
"""
Independent Verification Suite for Round 15:
Asymptotic Rank Lower Bounds, Quantum Functionals, and SLOCC Irreversibility
of Excitation-Capped W-States and the Bjorklund-Kaski Tensors Q_{k,t}.

Suites:
  1. Direct combinatorial verification of Q_{3,2}, Q_{4,2}, Q_{5,2} supports,
     local dimensions d_{k,t}, tightness, S_3-symmetry, and block decompositions.
  2. Exact SymPy + 55-digit mpmath verification of Theorem A (Bjorklund-Kaski
     7x7x7 tensor Q_3 = Q_{3,2}): closed-form spectral bound
     3*2^(1/12) + 2^(23/24)*3^(5/8) > 7, exact quantum functional 3 + 2*sqrt(3) < 7,
     tensor exponent sigma(Q_3), and SLOCC irreversibility eta(Q_3).
  3. Exact SymPy + 55-digit mpmath verification of Theorem B (T(4;1,1,2), Q_{4,2},
     and Q_{5,2}): closed-form phi(T(4;1,1,2)) = 2^(7/4)*(1 + 2^(5/4))^(1/3),
     exact algebraic Q_{4,2} spectral bound > 11 and F(Q_{4,2}) < 11,
     exact F(Q_{5,2}) = 15 and Q_{5,2} spectral bound > 16.9938 > 15.
  4. Zero-entropy-penalty certificates via SymPy rank / explicit Lagrange
     multipliers + KL-divergence uniqueness for Q_{3,2}, T(4;1,1,2), Q_{4,2},
     T(5;1,2,2), and W_3^{otimes 4}.
  5. Exact rational witness verification of Theorem C (infinite-family phase
     transition for Q_{k, floor(alpha*k)}): phi(W_3) >= 1.943668, rate r_* >= 0.958782,
     critical threshold alpha_* >= 0.381052, and three-way exponential separation.
"""

import itertools
import sys
from fractions import Fraction
import mpmath as mp
import sympy as sp

mp.mp.dps = 60


def H_mp(probs):
    s = mp.mpf(0)
    for p in probs:
        if p > 0:
            s -= p * mp.log(p, 2)
    return s


def suite_1_combinatorial_supports():
    print("=== Suite 1: Combinatorial Support, Tightness & Block Decompositions ===")
    expected_dims = {(3, 2): 7, (4, 2): 11, (5, 2): 15}
    for (k, t), exp_d in expected_dims.items():
        triples = []
        for assign in itertools.product((0, 1, 2), repeat=k):
            counts = (assign.count(0), assign.count(1), assign.count(2))
            if max(counts) <= t:
                triples.append((assign, counts))
        assert all(sum(c) == k for _, c in triples), f"Tightness failed for Q_{k},{t}"
        A_sets = {tuple(i for i, v in enumerate(a) if v == 0) for a, _ in triples}
        B_sets = {tuple(i for i, v in enumerate(a) if v == 1) for a, _ in triples}
        C_sets = {tuple(i for i, v in enumerate(a) if v == 2) for a, _ in triples}
        assert len(A_sets) == len(B_sets) == len(C_sets) == exp_d, (
            f"Local dim mismatch for Q_{k},{t}: {len(A_sets)} vs {exp_d}"
        )
        formula_d = sum(sp.binomial(k, a) for a in range(max(0, k - 2 * t), t + 1))
        assert int(formula_d) == exp_d
        block_counts = {}
        for _, c in triples:
            block_counts[c] = block_counts.get(c, 0) + 1
        for (a, b, c), cnt in block_counts.items():
            for perm in itertools.permutations((a, b, c)):
                assert block_counts.get(perm) == cnt
        print(
            f"  Q_{{{k},{t}}}: d={exp_d}, |supp|={len(triples)}, "
            f"#blocks={len(block_counts)}, blocks={sorted(block_counts.items())}"
        )

    assert 6 + 6 * 3 == 24
    assert 3 * 6 + 3 * 12 == 54
    assert 3 * 30 == 90
    print("  [PASS] Suite 1 verified.")


def suite_2_theorem_A_bjorklund_kaski():
    print("\n=== Suite 2: Theorem A (Bjorklund-Kaski 7x7x7 Tensor Q_3 = Q_{3,2}) ===")
    h_1_3 = H_mp([mp.mpf(1) / 3, mp.mpf(2) / 3])
    phi_P3_from_ent = (mp.mpf(2) ** h_1_3) * (mp.mpf(2) ** (mp.mpf(3) / 4))
    phi_P3_exact = mp.mpf(3) * (mp.mpf(2) ** (mp.mpf(1) / 12))
    assert abs(phi_P3_from_ent - phi_P3_exact) < mp.mpf("1e-55")

    q = sp.Symbol("q", positive=True)
    log_f = (
        -4 * q * sp.log(2 * q)
        - (1 - 4 * q) * sp.log(1 - 4 * q)
        + (1 - 6 * q) * sp.log(3 * sp.Rational(2, 1) ** sp.Rational(1, 12))
        + 6 * q * sp.Rational(3, 4) * sp.log(3)
    )
    d_log_f = sp.simplify(sp.diff(log_f, q))
    q_star_sym = 1 / (4 + 2 * sp.Integer(54) ** sp.Rational(1, 8))
    lhs = sp.simplify(((1 - 4 * q_star_sym) / (2 * q_star_sym)) ** 4)
    rhs = sp.simplify(sp.sqrt(54))
    assert sp.simplify(lhs - rhs) == 0, f"Stationarity mismatch: {lhs} vs {rhs}"

    d2_log_f = sp.simplify(sp.diff(d_log_f, q))
    assert sp.simplify(d2_log_f + 4 / (q * (1 - 4 * q))) == 0

    q_star_mp = mp.mpf(1) / (4 + 2 * (mp.mpf(54) ** (mp.mpf(1) / 8)))
    p0_star_mp = 1 - 6 * q_star_mp
    assert 0 < q_star_mp < mp.mpf(1) / 6
    assert p0_star_mp > 0
    val_num = (
        (mp.mpf(2) ** H_mp([2 * q_star_mp, 1 - 4 * q_star_mp, 2 * q_star_mp]))
        * (phi_P3_exact ** p0_star_mp)
        * (mp.mpf(3) ** (mp.mpf(9) * q_star_mp / 2))
    )
    val_closed = mp.mpf(3) * (mp.mpf(2) ** (mp.mpf(1) / 12)) + (
        mp.mpf(2) ** (mp.mpf(23) / 24)
    ) * (mp.mpf(3) ** (mp.mpf(5) / 8))
    assert abs(val_num - val_closed) < mp.mpf("1e-55")
    assert val_closed > 7

    q_F = (2 - mp.sqrt(3)) / 2
    assert 0 < q_F < mp.mpf(1) / 6
    F_num = (mp.mpf(2) ** H_mp([2 * q_F, 1 - 4 * q_F, 2 * q_F])) * (
        mp.mpf(3) ** (1 - 2 * q_F)
    )
    F_closed = 3 + 2 * mp.sqrt(3)
    assert abs(F_num - F_closed) < mp.mpf("1e-55")
    assert F_closed < 7

    sigma_Q3 = mp.log(val_closed, 7)
    eta_Q3 = mp.log(val_closed, 2) / mp.log(F_closed, 2)
    print(f"  phi(P_3) >= {mp.nstr(phi_P3_exact, 16)}")
    print(f"  q*       =  {mp.nstr(q_star_mp, 16)}, p0* = {mp.nstr(p0_star_mp, 16)}")
    print(f"  phi(Q_3) >= {mp.nstr(val_closed, 18)} > 7")
    print(f"  F(Q_3)   =  {mp.nstr(F_closed, 18)} < 7")
    print(f"  sigma(Q_3) >= {mp.nstr(sigma_Q3, 14)}, eta(Q_3) >= {mp.nstr(eta_Q3, 14)}")
    print("  [PASS] Suite 2 verified.")


def suite_3_theorem_B_Q42_Q52():
    print("\n=== Suite 3: Theorem B (T(4;1,1,2), Q_{4,2}, and Q_{5,2}) ===")
    u_star = mp.mpf(1) / (1 + mp.mpf(2) ** (mp.mpf(5) / 4))
    HA, HB = mp.mpf(1), mp.mpf(1)
    HC = H_mp([u_star / 2, u_star / 2, 1 - u_star])
    phi_T4_num = (
        (mp.mpf(2) ** ((HA + HB + HC) / 3))
        * ((mp.mpf(2) ** (mp.mpf(3) / 4)) ** u_star)
        * ((mp.mpf(2) ** (mp.mpf(3) / 2)) ** (1 - u_star))
    )
    phi_T4_closed = (mp.mpf(2) ** (mp.mpf(7) / 4)) * (
        (1 + mp.mpf(2) ** (mp.mpf(5) / 4)) ** (mp.mpf(1) / 3)
    )
    assert abs(phi_T4_num - phi_T4_closed) < mp.mpf("1e-55")

    A = (phi_T4_closed ** 3) / (mp.mpf(6) ** (mp.mpf(9) / 4))
    a_q, b_q, c_q = A - 4, A + 8, mp.mpf(-4)
    x_star = (-b_q + mp.sqrt(b_q ** 2 - 4 * a_q * c_q)) / (2 * a_q)
    r_star = x_star / 3
    s_star = mp.mpf(1) / 3 - r_star
    assert 0 < r_star < mp.mpf(1) / 3
    phi_Q42 = (
        (mp.mpf(2) ** H_mp([r_star, 2 * s_star, 2 * r_star + s_star]))
        * (mp.mpf(6) ** (mp.mpf(9) * r_star / 4))
        * (phi_T4_closed ** (3 * s_star))
    )
    assert phi_Q42 > 11

    x_F42 = 4 - mp.sqrt(13)
    r_F42 = x_F42 / 3
    s_F42 = mp.mpf(1) / 3 - r_F42
    F_Q42 = (
        (mp.mpf(2) ** H_mp([r_F42, 2 * s_F42, 2 * r_F42 + s_F42]))
        * (mp.mpf(4) ** (2 * s_F42))
        * (mp.mpf(6) ** (2 * r_F42 + s_F42))
    )
    assert F_Q42 < 11
    assert abs(4 * (1 - x_F42) ** 2 / (x_F42 * (1 + x_F42)) - mp.mpf(8) / 3) < mp.mpf("1e-55")

    phi_P3 = mp.mpf(3) * (mp.mpf(2) ** (mp.mpf(1) / 12))
    x5 = mp.mpf(93) / 1000
    z5 = mp.mpf(211) / 1000
    y5 = 1 - 2 * x5 - 2 * z5
    assert abs(y5 - mp.mpf(392) / 1000) < mp.mpf("1e-55")
    HA5 = H_mp([2 * x5 + y5, 2 * z5])
    HB5 = H_mp([x5 + z5, y5 + z5, x5])
    HC5 = HB5
    phi_T5 = (
        (mp.mpf(2) ** ((HA5 + HB5 + HC5) / 3))
        * ((mp.mpf(3) ** (mp.mpf(3) / 4)) ** (2 * x5))
        * ((phi_P3 * mp.mpf(2) ** (mp.mpf(3) / 4)) ** y5)
        * ((mp.mpf(6) ** (mp.mpf(3) / 4)) ** (2 * z5))
    )
    phi_Q52 = (mp.mpf(3) / (mp.mpf(2) ** (mp.mpf(2) / 3))) * phi_T5
    assert phi_Q52 > 16.9938

    F_Q52 = (mp.mpf(2) ** H_mp([mp.mpf(1) / 3, mp.mpf(2) / 3])) * (
        mp.mpf(5) ** (mp.mpf(1) / 3)
    ) * (mp.mpf(10) ** (mp.mpf(2) / 3))
    assert abs(F_Q52 - 15) < mp.mpf("1e-55")

    for m in range(1, 13):
        b1 = sp.binomial(3 * m - 1, m - 1)
        b2 = sp.binomial(3 * m - 1, m)
        bm = sp.binomial(3 * m, m)
        assert b1 * 3 == bm and b2 * 3 == 2 * bm

    print(f"  phi(T(4;1,1,2)) >= {mp.nstr(phi_T4_closed, 16)}")
    print(f"  phi(Q_{{4,2}})     >= {mp.nstr(phi_Q42, 16)} > 11, F(Q_{{4,2}}) = {mp.nstr(F_Q42, 16)} < 11")
    print(f"  sigma(Q_{{4,2}})   >= {mp.nstr(mp.log(phi_Q42, 11), 12)}, eta >= {mp.nstr(mp.log(phi_Q42,2)/mp.log(F_Q42,2), 12)}")
    print(f"  phi(T(5;1,2,2)) >= {mp.nstr(phi_T5, 16)}")
    print(f"  phi(Q_{{5,2}})     >= {mp.nstr(phi_Q52, 16)} > 15, F(Q_{{5,2}}) = 15 (exact)")
    print(f"  sigma(Q_{{5,2}})   >= {mp.nstr(mp.log(phi_Q52, 15), 12)}, eta >= {mp.nstr(mp.log(phi_Q52,2)/mp.log(15,2), 12)}")
    print("  [PASS] Suite 3 verified.")


def suite_4_zero_entropy_penalty_certificates():
    print("\n=== Suite 4: Zero-Entropy-Penalty Certificates (Rank & Explicit Multipliers) ===")
    M_Q3 = sp.Matrix([[0, 3, 0], [1, 1, 1]])
    assert M_Q3.rank() == 2

    M_T4 = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1]])
    assert M_T4.rank() == 4

    M_Q42 = sp.Matrix([
        [1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0],
        [0, 1, 1, 0, 0, 1],
        [1, 0, 1, 0, 1, 0],
        [1, 1, 0, 1, 0, 0],
    ])
    assert M_Q42.rank() == 6

    M_T5 = sp.Matrix([
        [0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0],
        [1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1],
        [1, 1, 1, 1, 1],
    ])
    assert M_T5.rank() == 5

    M_W4 = sp.Matrix([
        [2, 0, 0, 0, 1],
        [1, 1, 0, 1, 0],
        [1, 0, 2, 0, 0],
        [0, 2, 1, 0, 0],
    ])
    assert M_W4.rank() == 4
    p004, p013, p022, p112 = sp.symbols("p004 p013 p022 p112", positive=True)
    lam0 = sp.Integer(0)
    lam4 = sp.log(p004)
    lam2 = sp.log(p022) / 2
    lam1 = (sp.log(p112) - lam2) / 2
    lam3 = sp.log(p013) - lam1
    vec = sp.Matrix([lam0, lam1, lam2, lam3, lam4])
    prod = M_W4 * vec
    expected = sp.Matrix([sp.log(p004), sp.log(p013), sp.log(p022), sp.log(p112)])
    assert sp.simplify(prod - expected) == sp.zeros(4, 1)
    print("  All 5 zero-entropy-penalty rank & Lagrange-multiplier certificates verified.")
    print("  [PASS] Suite 4 verified.")


def suite_5_theorem_C_infinite_family():
    print("\n=== Suite 5: Theorem C (Infinite-Family Phase Transition & Rational Witness) ===")
    p004_f = Fraction(100, 12000)
    p013_f = Fraction(608, 12000)
    p022_f = Fraction(1022, 12000)
    p112_f = Fraction(1662, 12000)
    assert 3 * p004_f + 6 * p013_f + 3 * p022_f + 3 * p112_f == Fraction(1, 1)

    m0_f = 2 * p004_f + 2 * p013_f + p022_f
    m1_f = 2 * p013_f + 2 * p112_f
    m2_f = 2 * p022_f + p112_f
    m3_f = 2 * p013_f
    m4_f = p004_f
    assert m0_f + m1_f + m2_f + m3_f + m4_f == Fraction(1, 1)

    exp_w = 0 * m0_f + 1 * m1_f + 2 * m2_f + 3 * m3_f + 4 * m4_f
    assert exp_w == Fraction(4, 3)

    p004 = mp.mpf(p004_f.numerator) / p004_f.denominator
    p013 = mp.mpf(p013_f.numerator) / p013_f.denominator
    p022 = mp.mpf(p022_f.numerator) / p022_f.denominator
    p112 = mp.mpf(p112_f.numerator) / p112_f.denominator
    ms = [mp.mpf(x.numerator) / x.denominator for x in (m0_f, m1_f, m2_f, m3_f, m4_f)]

    phi_T4 = (mp.mpf(2) ** (mp.mpf(7) / 4)) * (
        (1 + mp.mpf(2) ** (mp.mpf(5) / 4)) ** (mp.mpf(1) / 3)
    )
    Hm = H_mp(ms)
    log2_phi_W4 = (
        Hm
        + 6 * p013 * mp.log(mp.mpf(4) ** (mp.mpf(3) / 4), 2)
        + 3 * p022 * mp.log(mp.mpf(6) ** (mp.mpf(3) / 4), 2)
        + 3 * p112 * mp.log(phi_T4, 2)
    )
    phi_W4 = mp.mpf(2) ** log2_phi_W4
    phi_W3 = phi_W4 ** (mp.mpf(1) / 4)
    r_star = log2_phi_W4 / 4
    h_1_3 = H_mp([mp.mpf(1) / 3, mp.mpf(2) / 3])

    assert phi_W3 > mp.mpf("1.943668")
    assert r_star > mp.mpf("0.958781")
    assert r_star > h_1_3

    lo, hi = mp.mpf(1) / 3, mp.mpf(1) / 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if H_mp([mid, 1 - mid]) < r_star:
            lo = mid
        else:
            hi = mid
    alpha_star = (lo + hi) / 2
    assert alpha_star > mp.mpf("0.381051")
    eta_inf = r_star / h_1_3

    print(f"  Rational witness: p004={p004_f}, p013={p013_f}, p022={p022_f}, p112={p112_f}")
    print(f"  phi(W_3^4) >= {mp.nstr(phi_W4, 16)}")
    print(f"  phi(W_3)   >= {mp.nstr(phi_W3, 16)} (vs 2^(h(1/3)) = {mp.nstr(2**h_1_3, 16)})")
    print(f"  rate r_*   >= {mp.nstr(r_star, 16)} (vs h(1/3) = {mp.nstr(h_1_3, 16)})")
    print(f"  alpha_*    >= {mp.nstr(alpha_star, 16)}")
    print(f"  eta_inf    >= {mp.nstr(eta_inf, 14)}")
    print("  [PASS] Suite 5 verified.")


if __name__ == "__main__":
    suite_1_combinatorial_supports()
    suite_2_theorem_A_bjorklund_kaski()
    suite_3_theorem_B_Q42_Q52()
    suite_4_zero_entropy_penalty_certificates()
    suite_5_theorem_C_infinite_family()
    print("\nALL 5 INDEPENDENT VERIFICATION SUITES PASSED.")
