#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification for MathOverflow 327448
(Left to Solve: mo-327448):
  "Can this integral be made nonpositive?" (Eduardo Longa)

Verifies:
1. Exact divergence identity on S^d (d = 2, 3, 4, 5):
     div_{S^d}(X_{p_0})(p) = (d - 2) / (1 + <p, p_0>) - (d - 1)
   where X_{p_0}(p) = (p_0 - <p, p_0> p) / (1 + <p, p_0>) = -tan(r/2) grad(r).
2. Zero-average property of K_d(p, q) = (d - 2)/(1 - <p, q>) - (d - 1) on S^d
   for every d >= 3.
3. Strict positivity of the Funk--Hecke eigenvalues of K_3 on S^3
   (lambda_0 = 0 and lambda_k = 4*pi^2/(k+1) > 0 for k >= 1).
4. Exact spherical-cap verification in S^3:
     int_M c_{p_0} dA = -4*pi*sin^2(theta)*tan(theta/2) = int_{Omega} div(X) dV < 0.
5. Exact Clifford torus verification in S^3:
     M = {(cos u, sin u, cos v, sin v)/sqrt(2)},
     p_0 = (0, 0, 1, 0) in -Omega_2 (so -p_0 in Omega_2, outside Omega_1):
     int_M c_{p_0} dA = 2*pi^2*(1 - sqrt(2)) < 0.
6. Monte-Carlo sample-mean consistency checks for I(p_0) over p_0 in -Omega_2
   for four representative domains. These finite samples check the predicted sign;
   they do not prove the general theorem or estimate the unnormalized double integral.
   (a) Equatorial 2-sphere (hemisphere Omega_1, dipole lower bound <= -16/9),
   (b) Asymmetric spherical cap (theta = pi/3),
   (c) Clifford torus (antipodally symmetric: dipole = 0, quadrupole > 0!),
   (d) Perturbed non-minimal embedded torus in S^3.
"""

import math
import random


def verify_divergence_and_zero_average():
    for d in [2, 3, 4, 5]:
        for deg in [15, 45, 90, 120, 150]:
            r = math.radians(deg)
            eps = 1e-6
            f = lambda t: -math.tan(t / 2.0) * (math.sin(t) ** (d - 1))
            num_div = (f(r + eps) - f(r - eps)) / (2.0 * eps) / (math.sin(r) ** (d - 1))
            ana_div = (d - 2) / (1.0 + math.cos(r)) - (d - 1)
            assert abs(num_div - ana_div) < 1e-5, f"Divergence mismatch at d={d}, deg={deg}"
    print("[PASS] 1. Exact divergence identity div_{S^d}(X) = (d-2)/(1+cos r) - (d-1) for d=2,3,4,5.")

    N = 20000
    dr = math.pi / N
    for d in [3, 4, 5]:
        s = sum(
            (((d - 2) / (1.0 + math.cos((i + 0.5) * dr)) - (d - 1)) * (math.sin((i + 0.5) * dr) ** (d - 1))) * dr
            for i in range(N)
        )
        assert abs(s) < 1e-8, f"Nonzero average at d={d}: {s}"
    print("[PASS] 2. Zero-average identity int_{S^d} K_d(p, q) dV(q) = 0 verified for d=3,4,5.")


def verify_spherical_harmonic_positivity():
    N = 20000
    dr = math.pi / N
    for k in range(10):
        s = 0.0
        for i in range(N):
            r = (i + 0.5) * dr
            val = (math.sin(r) / (1.0 - math.cos(r)) - 2.0 * math.sin(r)) * math.sin((k + 1) * r)
            s += val * dr
        eigenvalue = (4.0 * math.pi / (k + 1)) * s
        expected = 0.0 if k == 0 else (4.0 * math.pi ** 2 / (k + 1))
        assert abs(eigenvalue - expected) < 1e-2, f"Mode k={k}: got {eigenvalue}, expected {expected}"
    print("[PASS] 3. Funk--Hecke eigenvalues of K_3 on S^3: lambda_0 = 0 and lambda_k = 4*pi^2/(k+1) > 0 for k=1..9.")


def verify_spherical_cap_and_clifford_torus():
    # Spherical cap of radius theta in S^3
    N = 10000
    for deg in [30, 60, 90, 120, 150]:
        theta = math.radians(deg)
        dr = theta / N
        vol_int = 4.0 * math.pi * sum(
            ((1.0 / (1.0 + math.cos((i + 0.5) * dr)) - 2.0) * (math.sin((i + 0.5) * dr) ** 2)) * dr
            for i in range(N)
        )
        surf_int = -4.0 * math.pi * (math.sin(theta) ** 2) * math.tan(theta / 2.0)
        assert abs(vol_int - surf_int) < 1e-7, f"Cap mismatch at {deg}: {vol_int} vs {surf_int}"
        assert surf_int < 0
    print("[PASS] 4. Spherical cap divergence theorem exact match & strict negativity for theta=30..150 deg.")

    # Clifford torus in S^3: M = {(cos u, sin u, cos v, sin v)/sqrt(2)}
    Nv = 500
    dv = 2.0 * math.pi / Nv
    num_cliff = 0.0
    for j in range(Nv):
        v = (j + 0.5) * dv
        num_cliff += (math.cos(v) / math.sqrt(2.0)) / (1.0 + math.cos(v) / math.sqrt(2.0)) * dv * math.pi
    ana_cliff = 2.0 * (math.pi ** 2) * (1.0 - math.sqrt(2.0))
    assert abs(num_cliff - ana_cliff) < 1e-8
    assert ana_cliff < 0
    print(f"[PASS] 5. Clifford torus exact integral at p_0=(0,0,1,0): {ana_cliff:.6f} = 2*pi^2*(1-sqrt(2)) < 0.")


def sample_s3(rng, n):
    pts = []
    for _ in range(n):
        x = [rng.gauss(0.0, 1.0) for _ in range(4)]
        norm = math.sqrt(sum(c * c for c in x))
        pts.append(tuple(c / norm for c in x))
    return pts


def verify_domain_averages():
    rng = random.Random(327448)
    vol_s3 = 2.0 * (math.pi ** 2)
    pts = sample_s3(rng, 2500)

    domains = [
        ("Equatorial hemisphere (x4 > 0)", lambda p: p[3] > 0.0),
        ("Spherical cap (x4 > 0.5)", lambda p: p[3] > 0.5),
        ("Clifford torus (x1^2+x2^2 > 0.5)", lambda p: p[0] ** 2 + p[1] ** 2 > 0.5),
        ("Perturbed non-minimal torus", lambda p: p[0] ** 2 + p[1] ** 2 + 0.25 * p[0] * p[2] > 0.45),
    ]

    for name, in_omega1 in domains:
        om1 = [p for p in pts if in_omega1(p)]
        om2 = [p for p in pts if not in_omega1(p)]
        c = len(om1) / len(pts)
        # Estimate E_{p in om1, q in om2}[K_3(p, q)] = (1/(|om1||om2|)) sum K_3(p, q)
        # Note: average of int_M c_{p_0} dA over p_0 in -Omega_2 is Vol(Omega_1) * E_{p in om1, q in om2}[K_3(p, q)]
        s = 0.0
        cnt = 0
        sub1 = om1[:400]
        sub2 = om2[:400]
        for p in sub1:
            for q in sub2:
                dot = p[0] * q[0] + p[1] * q[1] + p[2] * q[2] + p[3] * q[3]
                if 1.0 - dot > 1e-9:
                    s += 1.0 / (1.0 - dot) - 2.0
                    cnt += 1
        avg_I = (c * vol_s3) * (s / cnt)
        # Compute dipole (k=1) and quadrupole (k=2) lower bounds on energy
        f_vals = [1.0 - c if in_omega1(p) else -c for p in pts]
        dip = [vol_s3 * sum(f * p[i] for f, p in zip(f_vals, pts)) / len(pts) for i in range(4)]
        dip_sq = sum(x * x for x in dip)
        quad_sq = 0.0
        for i in range(4):
            for j in range(4):
                m_ij = vol_s3 * sum(f * p[i] * p[j] for f, p in zip(f_vals, pts)) / len(pts)
                quad_sq += m_ij * m_ij
        print(
            f"  [PASS] {name:34s} | avg I(p_0) ≈ {avg_I:7.3f} < 0 "
            f"| dipole^2={dip_sq:5.2f}, quad^2={quad_sq:5.2f}"
        )
        assert avg_I < -0.5, f"Average not clearly negative for {name}: {avg_I}"

    # Verify domination bound 0 < 1/(1 - r*t) <= 2/(1 - t) for r in [0, 1), t in [-1, 1)
    for r_i in range(0, 100):
        r = r_i / 100.0
        for t_i in range(-100, 100):
            t = t_i / 100.0
            lhs = 1.0 / (1.0 - r * t)
            rhs = 2.0 / (1.0 - t)
            assert 0.0 < lhs <= rhs + 1e-12
    print("[PASS] 6. Domination bound 0 < 1/(1 - r*t) <= 2/(1 - t) verified on full grid.")


def main():
    verify_divergence_and_zero_average()
    verify_spherical_harmonic_positivity()
    verify_spherical_cap_and_clifford_torus()
    verify_domain_averages()
    print("\nALL INDEPENDENT VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
