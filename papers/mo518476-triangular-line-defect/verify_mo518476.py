#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification for MathOverflow 518476:
Spectrum of the discrete Schrodinger operator H_A = A_Delta + A * 1_{n2=0}
on l^2(Z^2) for the triangular lattice with a binary line defect.
"""

import cmath
import math


def E_A(A: float, c: float) -> float:
    """Exact defect-band dispersion E_A(c) = c^2 - 2 + sgn(A) * sqrt(A^2 + 4 c^2)."""
    if A == 0.0:
        return c * c - 2.0
    s = 1.0 if A > 0.0 else -1.0
    return c * c - 2.0 + s * math.sqrt(A * A + 4.0 * c * c)


def decay_rate(A: float, c: float) -> float:
    """Exact transverse decay rate r(A, c) in (-1, 1) satisfying c(r^-1 - r) = A (for A > 0) or similar."""
    if c == 0.0:
        return 0.0
    s = 1.0 if A > 0.0 else -1.0
    # E_A(c) - (c^2 - 2) = s * sqrt(A^2 + 4 c^2) = 2 c r + A
    return (s * math.sqrt(A * A + 4.0 * c * c) - A) / (2.0 * c)


def exact_defect_interval(A: float):
    """Exact closed image I_def(A) = E_A([0, 2])."""
    if A > 0.0:
        return (A - 2.0, 2.0 + math.sqrt(A * A + 16.0))
    elif A < 0.0:
        if A <= -2.0:
            return (A - 2.0, 2.0 - math.sqrt(A * A + 16.0))
        else:
            # Interior minimum at c_* = sqrt(1 - A^2/4), value -3 - A^2/4
            low = -3.0 - (A * A) / 4.0
            high = max(E_A(A, 0.0), E_A(A, 2.0))
            return (low, high)
    else:
        return (-2.0, 2.0)


def jacobi_eigenvalues(mat, tol=1e-12, max_sweeps=60):
    """Pure-Python symmetric Jacobi eigenvalue solver for small real symmetric matrices."""
    n = len(mat)
    a = [row[:] for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                v = abs(a[p][q])
                if v > max_off:
                    max_off = v
        if max_off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < tol * 0.1:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return sorted(a[i][i] for i in range(n))


def build_fiber_matrix(A: float, k: float, M: int):
    """Build (2M+1)x(2M+1) truncated gauge-transformed fiber matrix H_tilde_A(k)."""
    c = 2.0 * math.cos(k / 2.0)
    diag = c * c - 2.0
    N = 2 * M + 1
    mat = [[0.0] * N for _ in range(N)]
    for i in range(N):
        mat[i][i] = diag + (A if i == M else 0.0)
        if i + 1 < N:
            mat[i][i + 1] = c
            mat[i + 1][i] = c
    return mat


def test_1_unperturbed_symbol():
    """Test 1: Verify unperturbed triangular-lattice symbol h(k1, k2) has exact range [-3, 6]."""
    grid = 200
    lo, hi = 1e9, -1e9
    for i in range(grid + 1):
        k1 = -math.pi + 2.0 * math.pi * i / grid
        for j in range(grid + 1):
            k2 = -math.pi + 2.0 * math.pi * j / grid
            val = 2.0 * math.cos(k1) + 2.0 * math.cos(k2) + 2.0 * math.cos(k1 - k2)
            # Check algebraic identity h(k1, k2) = c^2 - 2 + 2 c cos(k2 - k1/2)
            c = 2.0 * math.cos(k1 / 2.0)
            val_id = c * c - 2.0 + 2.0 * c * math.cos(k2 - k1 / 2.0)
            assert abs(val - val_id) < 1e-12
            if val < lo:
                lo = val
            if val > hi:
                hi = val
    # Exact extrema
    h_min = 2.0 * math.cos(2 * math.pi / 3) + 2.0 * math.cos(-2 * math.pi / 3) + 2.0 * math.cos(4 * math.pi / 3)
    h_max = 2.0 * math.cos(0.0) + 2.0 * math.cos(0.0) + 2.0 * math.cos(0.0)
    assert abs(h_min - (-3.0)) < 1e-12
    assert abs(h_max - 6.0) < 1e-12
    assert lo >= -3.0 - 1e-12 and hi <= 6.0 + 1e-12
    print("[PASS] Test 1: Unperturbed triangular-lattice symbol range is exactly [-3, 6].")


def test_2_fiber_eigenvalue_and_birman_schwinger():
    """Test 2: Verify exact fiber eigenvector equation, decay |r|<1, and Birman-Schwinger identity."""
    for A in [-10.0, -5.0, -3.0, -1.5, -0.5, 0.5, 2.0, 8.0, 10.0, 20.0]:
        for k_deg in [0, 30, 60, 90, 120, 150, 180]:
            k = math.radians(k_deg)
            c = 2.0 * math.cos(k / 2.0)
            r = decay_rate(A, c)
            E = E_A(A, c)
            assert abs(r) < 1.0 - 1e-12 or c == 0.0
            # Check eigenvector equation on n in [-10, 10]
            def phi(n):
                return (r ** abs(n)) if (r != 0.0 or n == 0) else 0.0
            for n in range(-10, 11):
                lhs = (c * c - 2.0) * phi(n) + c * (phi(n + 1) + phi(n - 1)) + (A if n == 0 else 0.0) * phi(n)
                rhs = E * phi(n)
                assert abs(lhs - rhs) < 1e-11, f"Mismatch at A={A}, k={k_deg}, n={n}: {lhs} vs {rhs}"
            # Check Birman-Schwinger: 1 + A * G0(0,0; mu) = 0 where mu = E - (c^2 - 2)
            mu = E - (c * c - 2.0)
            if abs(mu) > 2.0 * c + 1e-12:
                sgn_mu = 1.0 if mu > 0 else -1.0
                G0 = -sgn_mu / math.sqrt(mu * mu - 4.0 * c * c)
                assert abs(1.0 + A * G0) < 1e-11
    print("[PASS] Test 2: Exact fiber eigenvector & Birman-Schwinger identity verified across all A and k.")


def test_3_weyl_sequence_2d_direct():
    """Test 3: Direct 2D verification of H_A psi_{k,L} = E_A(c) psi_{k,L} on all interior sites and O(1/(2L+1)) error."""
    for A in [0.5, 4.0, 10.0, -1.0, -5.0]:
        for k in [0.0, 0.7, 2.0 * math.pi / 3.0, math.pi]:
            c = 2.0 * math.cos(k / 2.0)
            r = decay_rate(A, c)
            E = E_A(A, c)
            # Check exact cancellation for L = 12, M = 40
            L = 12
            M = 40
            def psi(n1, n2):
                if abs(n1) > L or abs(n2) > M:
                    return 0.0j
                if c == 0.0:
                    return cmath.exp(1j * k * n1) if n2 == 0 else 0.0j
                return cmath.exp(1j * k * n1 + 0.5j * k * n2) * (r ** abs(n2))

            def H_psi(n1, n2):
                val = (psi(n1 + 1, n2) + psi(n1 - 1, n2)
                       + psi(n1, n2 + 1) + psi(n1, n2 - 1)
                       + psi(n1 + 1, n2 - 1) + psi(n1 - 1, n2 + 1))
                if n2 == 0:
                    val += A * psi(n1, 0)
                return val

            # Exact interior cancellation on |n1| <= L - 1, |n2| <= M - 2
            max_int_err = 0.0
            for n1 in range(-(L - 1), L):
                for n2 in range(-(M - 2), M - 1):
                    err = abs(H_psi(n1, n2) - E * psi(n1, n2))
                    if err > max_int_err:
                        max_int_err = err
            assert max_int_err < 1e-11, f"Interior error {max_int_err} at A={A}, k={k}"

            # Check Weyl quotient decays as O(1 / (2L + 1))
            ratios = []
            for L_test in [10, 40]:
                def psi_t(n1, n2, L0=L_test):
                    if abs(n1) > L0 or abs(n2) > M:
                        return 0.0j
                    if c == 0.0:
                        return cmath.exp(1j * k * n1) if n2 == 0 else 0.0j
                    return cmath.exp(1j * k * n1 + 0.5j * k * n2) * (r ** abs(n2))

                norm2 = 0.0
                res2 = 0.0
                for n1 in range(-(L_test + 1), L_test + 2):
                    for n2 in range(-M, M + 1):
                        v = psi_t(n1, n2)
                        norm2 += (v.real * v.real + v.imag * v.imag)
                        hv = (psi_t(n1 + 1, n2) + psi_t(n1 - 1, n2)
                              + psi_t(n1, n2 + 1) + psi_t(n1, n2 - 1)
                              + psi_t(n1 + 1, n2 - 1) + psi_t(n1 - 1, n2 + 1)
                              + (A * v if n2 == 0 else 0.0j))
                        d = hv - E * v
                        res2 += (d.real * d.real + d.imag * d.imag)
                ratios.append(res2 / norm2)
            # Ratio should drop by ~4x when L increases from 10 to 40
            assert ratios[1] < ratios[0] * 0.35, f"Weyl ratio failed to decay: {ratios}"
            # Also check explicit upper bound <= 36 / (2*L + 1)
            assert ratios[1] <= 36.0 / (2 * 40 + 1) + 1e-9
    print("[PASS] Test 3: Direct 2D Weyl-sequence interior cancellation and O(1/(2L+1)) decay verified.")


def test_4_finite_truncation_spectrum():
    """Test 4: Compare exact analytical spectrum against numerical Jacobi diagonalization of fiber matrices."""
    M = 24  # 49x49 matrix per fiber
    for A in [0.0, 2.0, 8.0, 10.0, -1.0, -2.5, -5.0]:
        all_eigs = []
        k_samples = [math.pi * j / 24 for j in range(25)]
        for k in k_samples:
            eigs = jacobi_eigenvalues(build_fiber_matrix(A, k, M))
            all_eigs.extend(eigs)
        num_min, num_max = min(all_eigs), max(all_eigs)
        if A == 0.0:
            exp_min, exp_max = -3.0, 6.0
        else:
            d_lo, d_hi = exact_defect_interval(A)
            exp_min = min(-3.0, d_lo)
            exp_max = max(6.0, d_hi)
        assert abs(num_min - exp_min) <= 4.0 * (1.0 - math.cos(math.pi / (M + 1))) + 1e-3, f"A={A}: num_min={num_min} vs {exp_min}"
        assert abs(num_max - exp_max) <= 4.0 * (1.0 - math.cos(math.pi / (M + 1))) + 1e-3, f"A={A}: num_max={num_max} vs {exp_max}"
        # Verify spectral gap when A > 8 or A < -3
        if A > 8.0:
            gap_eigs = [e for e in all_eigs if 6.01 < e < A - 2.0 - 0.01]
            assert len(gap_eigs) == 0, f"Unexpected eigenvalues in gap for A={A}: {gap_eigs}"
            # Check detached band populated near both endpoints
            assert any(abs(e - (A - 2.0)) < 1e-6 for e in all_eigs)
            assert any(abs(e - (2.0 + math.sqrt(A * A + 16.0))) < 1e-6 for e in all_eigs)
        if A < -3.0:
            d_lo, d_hi = exact_defect_interval(A)
            gap_eigs = [e for e in all_eigs if d_hi + 0.01 < e < -3.01]
            assert len(gap_eigs) == 0, f"Unexpected eigenvalues in lower gap for A={A}: {gap_eigs}"
            assert any(abs(e - d_lo) < 1e-6 for e in all_eigs)
            assert any(abs(e - d_hi) < 1e-6 for e in all_eigs)
    print("[PASS] Test 4: Numerical fiber diagonalization matches exact spectrum and gaps across all regimes.")


def test_5_phase_transitions_and_square_comparison():
    """Test 5: Verify exact gap thresholds (A > 8, A < -3), bandwidth limits, and square-lattice comparison."""
    # Repulsive threshold A = 8: E_8(0) = 6, E_8(2) = 2 + sqrt(80)
    assert abs(E_A(8.0, 0.0) - 6.0) < 1e-12
    assert abs(E_A(8.0, 2.0) - (2.0 + math.sqrt(80.0))) < 1e-12
    # Bandwidth W(A) = 4 + sqrt(A^2 + 16) - A in (4, 8) for A > 0, decreasing to 4
    prev_w = 8.0
    for A in [0.1, 1.0, 8.0, 20.0, 100.0, 1000.0]:
        w = E_A(A, 2.0) - E_A(A, 0.0)
        assert 4.0 < w < 8.0
        assert w < prev_w
        prev_w = w
    assert abs((E_A(1000.0, 2.0) - E_A(1000.0, 0.0)) - (4.0 + 8.0 / 1000.0)) < 1e-7

    # Attractive interior-minimum threshold A = -2 and gap-opening threshold A = -3
    assert abs(E_A(-1.0, math.sqrt(0.75)) - (-3.25)) < 1e-12
    assert abs(E_A(-2.0, 0.0) - (-4.0)) < 1e-12
    assert abs(E_A(-3.0, 2.0) - (-3.0)) < 1e-12
    assert E_A(-3.1, 2.0) < -3.0

    # Square lattice comparison: bulk [-4, 4], defect band [-2 + sqrt(A^2+4), 2 + sqrt(A^2+4)],
    # gap opens iff -2 + sqrt(A^2+4) > 4 <=> sqrt(A^2+4) > 6 <=> |A| > sqrt(32) = 4*sqrt(2)
    A_sq_crit = math.sqrt(32.0)
    assert abs((-2.0 + math.sqrt(A_sq_crit ** 2 + 4.0)) - 4.0) < 1e-12
    print("[PASS] Test 5: Asymmetric thresholds (A > 8, A < -3), bandwidth W(A) -> 4, and square comparison verified.")


if __name__ == "__main__":
    test_1_unperturbed_symbol()
    test_2_fiber_eigenvalue_and_birman_schwinger()
    test_3_weyl_sequence_2d_direct()
    test_4_finite_truncation_spectrum()
    test_5_phase_transitions_and_square_comparison()
    print("\nALL 5/5 VERIFICATION TESTS PASSED.")
