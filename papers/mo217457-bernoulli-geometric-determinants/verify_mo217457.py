#!/usr/bin/env python3
"""
Zero-dependency exact rational verification script for MathOverflow 217457:
"Is this 2x2 determinant sequence positive and increasing?"
Uses only Python 3 standard library (fractions.Fraction, random).
"""

from fractions import Fraction
import random


def conv(u, v, n):
    return sum(u(k) * v(n - k) for k in range(n + 1))


def indep_s(a, b, c):
    def ab(n):
        return conv(a, b, n)
    return lambda n: conv(ab, c, n)


def compute_sequences(a, b, c, s, N):
    """Compute exact rational sequences alpha_n, beta_n (0..N+2), D_n, D_tilde_n (0..N)."""
    b0, c0, s0 = b(0), c(0), s(0)
    alpha = [Fraction(0)] * (N + 3)
    beta = [Fraction(0)] * (N + 3)
    alpha[0] = Fraction(1)
    alpha[1] = Fraction(0)
    alpha[2] = Fraction(-1) / (b0 * c0)
    beta[0] = Fraction(0)
    beta[1] = Fraction(1)
    beta[2] = -c(1) / c0 - Fraction(1) / b0

    for n in range(N):
        alpha[n + 3] = (
            alpha[n]
            - a(n + 1)
            - sum(s(k + 1) * alpha[n + 2 - k] for k in range(n + 2))
        ) / s0
        beta[n + 3] = (
            beta[n]
            - sum(s(k + 1) * beta[n + 2 - k] for k in range(n + 2))
            - a(n + 1) * c0
            + c0 * sum(a(k) * b(n + 2 - k) for k in range(n + 3))
        ) / s0

    D = [alpha[n] * beta[n + 1] - alpha[n + 1] * beta[n] for n in range(N + 1)]
    D_tilde = [alpha[n] * beta[n + 2] - alpha[n + 2] * beta[n] for n in range(N + 1)]
    return alpha, beta, D, D_tilde


def vec_fn(lst):
    return lambda k: lst[k] if 0 <= k < len(lst) else Fraction(0)


def poly_mul(p, q, deg):
    res = [Fraction(0)] * (deg + 1)
    for i in range(min(len(p), deg + 1)):
        for j in range(min(len(q), deg + 1 - i)):
            res[i + j] += p[i] * q[j]
    return res


def series_div(num, den, deg):
    """Exact power series division num(z) / den(z) mod z^(deg+1), assuming den[0] != 0."""
    q = [Fraction(0)] * (deg + 1)
    d0 = den[0]
    for n in range(deg + 1):
        acc = num[n] if n < len(num) else Fraction(0)
        for k in range(1, min(n + 1, len(den))):
            acc -= den[k] * q[n - k]
        q[n] = acc / d0
    return q


def test_suite_1_generating_functions():
    rng = random.Random(217457)
    N = 20
    for trial in range(10):
        # Random finite-support distributions with positive index-0 mass
        def rand_dist():
            d = rng.randint(1, 5)
            weights = [rng.randint(1, 10) for _ in range(d + 1)]
            tot = sum(weights)
            return [Fraction(w, tot) for w in weights]

        A = rand_dist()
        B = rand_dist()
        C = rand_dist()
        a, b, c = vec_fn(A), vec_fn(B), vec_fn(C)
        s = indep_s(a, b, c)
        alpha, beta, _, _ = compute_sequences(a, b, c, s, N)

        deg = N + 2
        S = poly_mul(poly_mul(A, B, deg), C, deg)
        den = list(S)
        if len(den) <= 3:
            den += [Fraction(0)] * (4 - len(den))
        den[3] -= Fraction(1)

        # Phi(z) = (S(z) - z^2 A(z)) / (S(z) - z^3)
        z2A = [Fraction(0), Fraction(0)] + A
        num_phi = [
            (S[i] if i < len(S) else Fraction(0)) - (z2A[i] if i < len(z2A) else Fraction(0))
            for i in range(deg + 1)
        ]
        phi = series_div(num_phi, den, deg)
        assert phi == alpha, f"Phi mismatch on trial {trial}"

        # Psi(z) = c0 * z * A(z) * (B(z) - z) / (S(z) - z^3)
        B_minus_z = list(B)
        if len(B_minus_z) < 2:
            B_minus_z += [Fraction(0)] * (2 - len(B_minus_z))
        B_minus_z[1] -= Fraction(1)
        zA = [Fraction(0)] + A
        num_psi = [C[0] * x for x in poly_mul(zA, B_minus_z, deg)]
        psi = series_div(num_psi, den, deg)
        assert psi == beta, f"Psi mismatch on trial {trial}"
    print("[PASS] Suite 1: Exact generating functions Phi(z) and Psi(z) verified (10 trials, up to n=22).")


def test_suite_2_coupled_counterexample():
    A = [Fraction(1, 2), Fraction(1, 2)]
    S = [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2)]
    a, s = vec_fn(A), vec_fn(S)
    alpha, beta, D, D_tilde = compute_sequences(a, a, a, s, 20)

    assert D[:5] == [Fraction(1), Fraction(4), Fraction(4), Fraction(1), Fraction(4)]
    assert D_tilde[0] == Fraction(-3) and D_tilde[1] == Fraction(-1)
    assert not (D[1] < D[2]) and not (D[2] < D[3])
    assert not (D_tilde[1] < D_tilde[0])
    for n in range(18):
        assert alpha[n + 3] == alpha[n]
    for n in range(1, 18):
        assert beta[n + 3] == beta[n]
        assert D[n + 3] == D[n]
    print("[PASS] Suite 2: Coupled fair-coin counterexample (Theorem 2) verified.")


def test_suite_3_independent_degenerate():
    # (a) a = (1/2, 1/2), b = (1), c = (1) -> D_0 = D_1 = 1
    a1, b1, c1 = vec_fn([Fraction(1, 2), Fraction(1, 2)]), vec_fn([Fraction(1)]), vec_fn([Fraction(1)])
    _, _, D1, _ = compute_sequences(a1, b1, c1, indep_s(a1, b1, c1), 6)
    assert D1[0] == Fraction(1) and D1[1] == Fraction(1)

    # (b) a = (1), b = (9/10, 0, 0, 1/10), c = (1) -> D_2 = D_3 = 100/81, D_tilde_0 = D_tilde_1 = -10/9
    a2 = vec_fn([Fraction(1)])
    b2 = vec_fn([Fraction(9, 10), Fraction(0), Fraction(0), Fraction(1, 10)])
    c2 = vec_fn([Fraction(1)])
    _, _, D2, Dt2 = compute_sequences(a2, b2, c2, indep_s(a2, b2, c2), 6)
    assert D2[2] == Fraction(100, 81) and D2[3] == Fraction(100, 81)
    assert Dt2[0] == Fraction(-10, 9) and Dt2[1] == Fraction(-10, 9)
    print("[PASS] Suite 3: Independent degenerate counterexamples (Theorem 3) verified.")


def test_suite_4_low_order_bounds():
    rng = random.Random(21745704)
    for _ in range(100):
        def rand_dist():
            d = rng.randint(1, 4)
            weights = [rng.randint(1, 10)] + [rng.randint(0, 10) for _ in range(d)]
            tot = sum(weights)
            return [Fraction(w, tot) for w in weights]

        a, b, c = vec_fn(rand_dist()), vec_fn(rand_dist()), vec_fn(rand_dist())
        s = indep_s(a, b, c)
        _, _, D, Dt = compute_sequences(a, b, c, s, 4)
        a0, a1 = a(0), a(1)
        b0, b1 = b(0), b(1)
        c0, c1, c2 = c(0), c(1), c(2)

        assert D[0] == Fraction(1)
        assert D[1] == Fraction(1) / (b0 * c0)
        assert D[1] >= D[0] > 0
        expected_diff_D = (c0 * (1 - a0 * b0) + b0 * c1 + a0 * b1 * c1 + a0 * b0 * c2) / (a0 * b0**2 * c0**2)
        assert D[2] - D[1] == expected_diff_D and D[2] >= D[1]
        assert Dt[0] == -(b0 * c1 + c0) / (b0 * c0) and Dt[0] < 0
        expected_diff_E = (a0 * b0 * c1 * (1 - b0 * c0) + b0 * c0 * (1 - a0 * c0) + a0 * b1 * c0) / (a0 * b0**2 * c0**2)
        assert (-Dt[1]) - (-Dt[0]) == expected_diff_E and Dt[1] <= Dt[0]
    print("[PASS] Suite 4: Unconditional low-order exact identities & inequalities (Theorem 4) verified (100 trials).")


def test_suite_5_bernoulli_infinite_horizon():
    cases = [
        (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(1, 4), Fraction(2, 5)),
        (Fraction(1), Fraction(1), Fraction(1, 2)),
        (Fraction(1), Fraction(3, 7), Fraction(1)),
        (Fraction(9, 10), Fraction(9, 10), Fraction(9, 10)),
        (Fraction(1, 10), Fraction(9, 10), Fraction(1, 2)),
    ]
    N = 25
    for p, q, r in cases:
        assert 0 < p <= 1 and 0 < q <= 1 and 0 < r <= 1 and q * r < 1
        a = vec_fn([p, 1 - p])
        b = vec_fn([q, 1 - q])
        c = vec_fn([r, 1 - r])
        s = indep_s(a, b, c)
        _, _, D, Dt = compute_sequences(a, b, c, s, N)
        R = (s(0) + s(1) + s(2)) / s(0)
        assert R > 1
        for n in range(1, N + 1):
            assert D[n] == (Fraction(1) / (q * r)) * (R ** (n - 1))
            assert -Dt[n] == ((s(0) + s(1)) / (s(0) * q * r)) * (R ** (n - 1))
        for n in range(N):
            assert 0 < D[n] < D[n + 1]
            assert Dt[n + 1] < Dt[n] < 0
    print("[PASS] Suite 5: Complete infinite-horizon Bernoulli geometric law & strict monotonicity (Theorem 5) verified.")


if __name__ == "__main__":
    test_suite_1_generating_functions()
    test_suite_2_coupled_counterexample()
    test_suite_3_independent_degenerate()
    test_suite_4_low_order_bounds()
    test_suite_5_bernoulli_infinite_horizon()
    print("ALL 5 VERIFICATION SUITES PASSED!")
