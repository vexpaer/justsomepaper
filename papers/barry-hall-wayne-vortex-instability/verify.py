#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification script for:
  "Non-Existence of Local Maxima and Opposite-Sign Linear Instability in the
   (1+N)-Vortex Problem (Resolution of the Barry-Hall-Wayne 2012 Hypothesis)"

Uses only the Python 3 standard library (math, fractions, random, sys).
"""

import math
import random
import sys
from fractions import Fraction


def assert_close(a, b, tol=1e-10, msg=""):
    if abs(a - b) > tol:
        raise AssertionError(f"FAIL {msg}: {a} vs {b} (diff={abs(a-b)})")


def pythagorean_unit_points(count):
    """Generate distinct rational points on S^1 via (1-t^2)/(1+t^2), 2t/(1+t^2)."""
    pts = []
    for k in range(count):
        t = Fraction(k, 3)
        denom = 1 + t * t
        x = (1 - t * t) / denom
        y = (2 * t) / denom
        assert x * x + y * y == 1
        pts.append((x, y))
    return pts


def verify_exact_rational_identities():
    """Exact Fraction verification of Theorem 1 and Corollary 1 on rational S^1 points."""
    print("[1/5] Verifying exact rational identities (Theorem 1 & Corollary 1)...")
    # Test N = 2..12 equal weights and unequal positive weights
    for N in range(2, 13):
        pts = pythagorean_unit_points(N)
        weight_sets = [
            [Fraction(1)] * N,
            [Fraction(10 + i, 10) for i in range(N)],
            [Fraction(100 + (i * 7) % 13, 100) for i in range(N)],
        ]
        for mu in weight_sets:
            M1 = sum(mu)
            M2 = sum(m * m for m in mu)
            cx = sum(mu[i] * pts[i][0] for i in range(N))
            cy = sum(mu[i] * pts[i][1] for i in range(N))
            S_mu = cx * cx + cy * cy

            # Build Hessian H (exact Fraction)
            H = [[Fraction(0)] * N for _ in range(N)]
            inv_chord_sum = Fraction(0)
            chord_sum = Fraction(0)
            for i in range(N):
                for j in range(N):
                    if i == j:
                        continue
                    dot = pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1]
                    d2 = (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2
                    assert d2 == 2 - 2 * dot
                    assert d2 > 0
                    val = mu[i] * mu[j] * (dot + Fraction(1, 1) / d2)
                    H[i][j] = -val
                    H[i][i] += val
                    inv_chord_sum += mu[i] * mu[j] / d2
                    chord_sum += mu[i] * mu[j] * d2

            # Identity 1: chord_sum = 2 * (M1^2 - S_mu)
            assert chord_sum == 2 * (M1 * M1 - S_mu), "Chord sum identity failed"
            assert M1 * M1 - S_mu > 0, "M1^2 - S_mu must be strictly positive"

            # Identity 2: tr(H) = S_mu - M2 + inv_chord_sum
            trH = sum(H[i][i] for i in range(N))
            assert trH == S_mu - M2 + inv_chord_sum, "Trace identity failed"

            # Weighted Cauchy-Schwarz: chord_sum * inv_chord_sum >= (M1^2 - M2)^2
            assert chord_sum * inv_chord_sum >= (M1 * M1 - M2) ** 2, "CS bound failed"

            # Theorem 1 sharp algebraic lower bound & S-independent lower bound
            lb_with_S = S_mu - M2 + (M1 * M1 - M2) ** 2 / (2 * (M1 * M1 - S_mu))
            lb_no_S = (M1 ** 4 - 4 * M1 * M1 * M2 + M2 * M2) / (2 * M1 * M1)
            assert trH >= lb_with_S >= lb_no_S, "Theorem 1 lower bound failed"

            # Verify row sum = 0 (rotational kernel)
            for i in range(N):
                assert sum(H[i]) == 0, "Row sum != 0"

            # Verify single-vortex perturbation & centered Rayleigh quotient when threshold holds
            if M1 ** 4 - 4 * M1 * M1 * M2 + M2 * M2 > 0:
                assert trH > 0
                best_k = max(range(N), key=lambda k: H[k][k])
                assert N * H[best_k][best_k] >= trH
                assert H[best_k][best_k] > 0
                # w = e_k - (1/N) * 1
                w = [Fraction(-1, N) for _ in range(N)]
                w[best_k] += 1
                assert sum(w) == 0
                wHw = sum(w[i] * H[i][j] * w[j] for i in range(N) for j in range(N))
                wnorm2 = sum(wi * wi for wi in w)
                assert wHw == H[best_k][best_k]
                assert wnorm2 == Fraction(N - 1, N)
                assert wHw / wnorm2 >= trH / (N - 1)
                assert wHw / wnorm2 >= lb_no_S / (N - 1)
    print("  OK: All exact rational identities & bounds verified for N=2..12.")


def verify_sharpness_n2_n3():
    """Exact verification of Theorem 3 (N=2 antipodal and N=3 equilateral local maxima)."""
    print("[2/5] Verifying sharpness for N=2 and N=3 (Theorem 3)...")
    # N = 2 antipodal: z1 = (1,0), z2 = (-1,0)
    # dot = -1, d2 = 4, f'' = -1 + 1/4 = -3/4
    H2 = [[Fraction(-3, 4), Fraction(3, 4)], [Fraction(3, 4), Fraction(-3, 4)]]
    assert H2[0][0] + H2[1][1] == Fraction(-3, 2)
    for v1 in range(-3, 4):
        for v2 in range(-3, 4):
            q = (
                H2[0][0] * v1 * v1
                + 2 * H2[0][1] * v1 * v2
                + H2[1][1] * v2 * v2
            )
            assert q == Fraction(-3, 4) * (v1 - v2) ** 2
            assert q <= 0
            assert (q == 0) == (v1 == v2)

    # N = 3 equilateral: pairwise dot = -1/2, d2 = 3, f'' = -1/2 + 1/3 = -1/6
    fpp = Fraction(-1, 2) + Fraction(1, 3)
    assert fpp == Fraction(-1, 6)
    H3 = [
        [2 * fpp, -fpp, -fpp],
        [-fpp, 2 * fpp, -fpp],
        [-fpp, -fpp, 2 * fpp],
    ]
    assert sum(H3[i][i] for i in range(3)) == Fraction(-1, 1)
    for v1 in range(-2, 3):
        for v2 in range(-2, 3):
            for v3 in range(-2, 3):
                v = [v1, v2, v3]
                q = sum(v[i] * H3[i][j] * v[j] for i in range(3) for j in range(3))
                expected = Fraction(-1, 6) * (
                    (v1 - v2) ** 2 + (v2 - v3) ** 2 + (v3 - v1) ** 2
                )
                assert q == expected
                assert q <= 0
                assert (q == 0) == (v1 == v2 == v3)
    print("  OK: N=2 antipodal (tr=-3/2) and N=3 equilateral (tr=-1) verified as strict local maxima mod rotation.")


def verify_sharp_trigonometric_bound():
    """Verify Theorem 2: csc^2 sum identity, convexity of psi, and sharp trace bound N(N^2-13)/12."""
    print("[3/5] Verifying Theorem 2 (sharp equal-weight bound N(N^2-13)/12)...")
    # 1. Exact trig sum: sum_{k=1}^{N-1} 1/sin^2(pi*k/N) = (N^2 - 1)/3
    for N in range(2, 51):
        s = sum(1.0 / (math.sin(math.pi * k / N) ** 2) for k in range(1, N))
        assert_close(s, (N * N - 1) / 3.0, tol=1e-9, msg=f"csc^2 sum N={N}")
        # Regular N-gon trace
        tr_reg = 0.0
        for i in range(N):
            for j in range(N):
                if i == j:
                    continue
                d = 2.0 * math.pi * (i - j) / N
                c = math.cos(d)
                tr_reg += c + 1.0 / (2.0 * (1.0 - c))
        assert_close(tr_reg, N * (N * N - 13) / 12.0, tol=1e-8, msg=f"reg trace N={N}")

    # 2. Check psi''(x) = (2 + cos x) / (2 (1 - cos x)^2) > 0 via finite differences
    for m in range(1, 1000):
        x = 2.0 * math.pi * m / 1000.0
        h = 1e-5
        psi = lambda u: 1.0 / (2.0 * (1.0 - math.cos(u)))
        d2_num = (psi(x + h) - 2.0 * psi(x) + psi(x - h)) / (h * h)
        d2_exact = (2.0 + math.cos(x)) / (2.0 * (1.0 - math.cos(x)) ** 2)
        assert d2_exact > 0
        if 0.05 < x < 2.0 * math.pi - 0.05:
            assert abs(d2_num - d2_exact) / d2_exact < 1e-4

    # 3. Stress-test 5,000 random and clustered configurations for N=2..12
    rng = random.Random(20261202)
    for N in range(2, 13):
        sharp_lb = N * (N * N - 13) / 12.0
        cs_lb = (N * N - 4 * N + 1) / 2.0
        for trial in range(400):
            if trial % 4 == 0:
                # Clustered configuration
                th = [rng.uniform(0.0, 0.3) for _ in range(N)]
            else:
                th = [rng.uniform(0.0, 2.0 * math.pi) for _ in range(N)]
            th.sort()
            # Ensure minimum separation
            ok = True
            for i in range(N):
                gap = (th[(i + 1) % N] - th[i]) % (2.0 * math.pi)
                if gap < 1e-5:
                    ok = False
                    break
            if not ok:
                continue
            tr = 0.0
            for i in range(N):
                for j in range(N):
                    if i == j:
                        continue
                    c = math.cos(th[i] - th[j])
                    tr += c + 1.0 / (2.0 * (1.0 - c))
            assert tr >= sharp_lb - 1e-9, f"Sharp bound violated at N={N}: {tr} < {sharp_lb}"
            assert tr >= cs_lb - 1e-9, f"CS bound violated at N={N}: {tr} < {cs_lb}"
            if N >= 4:
                assert tr > 0.999999, f"N>=4 trace <= 1? N={N}, tr={tr}"
    print("  OK: Theorem 2 sharp bound and 4,400+ random/clustered trials verified.")


def verify_weighted_threshold():
    """Verify Theorem 1 weighted threshold N_eff > 2 + sqrt(3) on random unequal weights."""
    print("[4/5] Verifying weighted threshold N_eff > 2 + sqrt(3)...")
    rng = random.Random(314159)
    thresh = 2.0 + math.sqrt(3.0)
    checked = 0
    for N in range(4, 11):
        for _ in range(300):
            mu = [rng.uniform(0.5, 1.5) for _ in range(N)]
            M1 = sum(mu)
            M2 = sum(m * m for m in mu)
            Neff = (M1 * M1) / M2
            if Neff <= thresh:
                continue
            th = [rng.uniform(0.0, 2.0 * math.pi) for _ in range(N)]
            # Skip near-collisions
            min_gap = min(
                abs(math.sin(0.5 * (th[i] - th[j])))
                for i in range(N)
                for j in range(i + 1, N)
            )
            if min_gap < 1e-4:
                continue
            tr = 0.0
            diag = [0.0] * N
            for i in range(N):
                for j in range(N):
                    if i == j:
                        continue
                    c = math.cos(th[i] - th[j])
                    val = mu[i] * mu[j] * (c + 1.0 / (2.0 * (1.0 - c)))
                    diag[i] += val
                    tr += val
            lb = (M1 ** 4 - 4.0 * M1 * M1 * M2 + M2 * M2) / (2.0 * M1 * M1)
            assert lb > 0
            assert tr >= lb - 1e-9
            assert max(diag) >= tr / N - 1e-9
            assert max(diag) > 0
            checked += 1
    print(f"  OK: Verified {checked} unequal-weight configurations with N_eff > 2 + sqrt(3).")


def verify_1d_second_derivative_test():
    """Verify that at N=4,5,6 regular N-gons, single-vortex perturbation strictly increases V."""
    print("[5/5] Verifying direct 1D perturbation V(theta + t*e_k) > V(theta) for N=4..8...")

    def V_equal(th):
        N = len(th)
        s = 0.0
        for i in range(N):
            for j in range(i + 1, N):
                c = math.cos(th[i] - th[j])
                s -= c + 0.5 * math.log(2.0 - 2.0 * c)
        return s

    for N in range(4, 9):
        th = [2.0 * math.pi * k / N for k in range(N)]
        V0 = V_equal(th)
        # By symmetry all diagonal entries equal tr(H)/N = (N^2 - 13)/12 > 0
        expected_d2 = (N * N - 13) / 12.0
        for t in [1e-4, -1e-4, 1e-3, -1e-3]:
            th_pert = list(th)
            th_pert[0] += t
            Vt = V_equal(th_pert)
            assert Vt > V0, f"Perturbation did not strictly increase V for N={N}, t={t}"
            approx_d2 = 2.0 * (Vt - V0) / (t * t)
            assert abs(approx_d2 - expected_d2) < 1e-2
    print("  OK: Single-vortex perturbation strictly increases V at all tested N=4..8.")


def main():
    verify_exact_rational_identities()
    verify_sharpness_n2_n3()
    verify_sharp_trigonometric_bound()
    verify_weighted_threshold()
    verify_1d_second_derivative_test()
    print("\nALL 5 VERIFICATION SUITES PASSED WITH 0 ERRORS.")


if __name__ == "__main__":
    main()
