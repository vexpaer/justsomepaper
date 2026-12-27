#!/usr/bin/env python3
"""
Numerical and symbolic verification for MathOverflow 163104:
"Symmetric matrices with rho(A) >> ||A||_infty".
"""
import math
import random
from fractions import Fraction


def mat_vec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(A))) for i in range(len(A))]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def norm2_sq(x):
    return sum(a * a for a in x)


def norm1(x):
    return sum(abs(a) for a in x)


def norm_inf(x):
    return max(abs(a) for a in x) if x else 0.0


def sigma(A):
    return max(sum(abs(x) for x in row) for row in A)


def height_vec(x):
    n2 = norm2_sq(x)
    assert n2 > 0
    return norm1(x) * norm_inf(x) / n2


def find_level_set_witness(A, v, rho, K):
    """Select the best geometric level slice, using lambda = 3*K."""
    n = len(v)
    lam = 3.0 * K
    assert lam >= 3.0 - 1e-12

    buckets = {}
    for i, vi in enumerate(v):
        avi = abs(vi)
        if avi > 0:
            k = math.floor(math.log(avi) / math.log(lam))
            while lam ** (k + 1) <= avi:
                k += 1
            while avi < lam ** k:
                k -= 1
            buckets.setdefault(k, []).append(i)

    best_x = None
    best_ratio = -1.0
    for idxs in buckets.values():
        xk = [v[i] if i in idxs else 0.0 for i in range(n)]
        nx2 = norm2_sq(xk)
        if nx2 == 0:
            continue
        Axk = mat_vec(A, xk)
        ratio = math.sqrt(norm2_sq(Axk) / nx2) / rho
        hk = height_vec(xk)
        assert hk <= lam ** 2 + 1e-9, f"Height {hk} > {lam**2}"
        if ratio > best_ratio:
            best_ratio = ratio
            best_x = xk

    return best_x, best_ratio, height_vec(best_x)


def power_top_eigenvector(A):
    """Jacobi diagonalization for a small real symmetric test matrix."""
    n = len(A)
    B = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(50 * n * n):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(B[i][j]) > mx:
                    mx = abs(B[i][j])
                    p, q = i, j
        if mx < 1e-13:
            break
        app, aqq, apq = B[p][p], B[q][q], B[p][q]
        theta = math.pi / 4.0 if abs(app - aqq) < 1e-15 else 0.5 * math.atan2(2.0 * apq, app - aqq)
        c, s = math.cos(theta), math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                bip, biq = B[i][p], B[i][q]
                B[i][p] = B[p][i] = c * bip + s * biq
                B[i][q] = B[q][i] = -s * bip + c * biq
        B[p][p] = c * c * app + 2 * s * c * apq + s * s * aqq
        B[q][q] = s * s * app - 2 * s * c * apq + c * c * aqq
        B[p][q] = B[q][p] = 0.0
        for i in range(n):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = c * vip + s * viq
            V[i][q] = -s * vip + c * viq
    best_j = max(range(n), key=lambda j: abs(B[j][j]))
    rho = abs(B[best_j][best_j])
    v = [V[i][best_j] for i in range(n)]
    return rho, v


def test_random_matrices():
    rng = random.Random(42)
    min_ratio = float("inf")
    max_height_ratio = 0.0
    count = 0
    for n in [2, 3, 5, 8, 12, 16]:
        for _ in range(25):
            M = [[0.0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i, n):
                    if rng.random() < 0.4:
                        val = rng.gauss(0, 1) * (10.0 ** rng.uniform(-2, 1))
                        M[i][j] = M[j][i] = val
            if sigma(M) == 0:
                M[0][0] = 1.0
            rho, v = power_top_eigenvector(M)
            if rho < 1e-9:
                continue
            K = sigma(M) / rho
            assert K >= 1.0 - 1e-9
            x, ratio, hx = find_level_set_witness(M, v, rho, K)
            assert ratio >= 2.0 / 15.0 - 1e-9, f"Failed bound: {ratio}"
            assert hx <= 9.0 * K * K + 1e-9, f"Height bound failed: {hx} vs {9*K*K}"
            assert hx <= 10.0 * (K ** 10) + 1e-9
            min_ratio = min(min_ratio, ratio)
            max_height_ratio = max(max_height_ratio, hx / (K * K))
            count += 1
    print(f"[PASS] Random symmetric matrices ({count} tested): min ||Ax||/(rho||x||) = {min_ratio:.6f} (>= 2/15 = {2/15:.6f}), max h(x)/K^2 = {max_height_ratio:.6f} (<= 9)")


def test_bipartite_level_decay():
    """
    Exact weighted star with two levels of sizes 1 and r^2 (r=3), K=3.
    Every single-level slice has zero quadratic form but nonzero image norm.
    """
    r = 3
    n = 1 + r * r
    A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    w = Fraction(1, r)
    for j in range(1, n):
        A[0][j] = w
        A[j][0] = w
    v = [Fraction(1)] + [Fraction(1, r)] * (r * r)
    assert mat_vec(A, v) == v
    sig = max(sum(abs(x) for x in row) for row in A)
    assert sig == Fraction(3)

    x0 = [Fraction(1)] + [Fraction(0)] * (n - 1)
    Ax0 = mat_vec(A, x0)
    assert dot(Ax0, x0) == 0
    assert norm2_sq(Ax0) == norm2_sq(x0) == 1
    print("[PASS] Exact rational bipartite level-decay witness (n=10, K=3)")


def test_exact_rational_proof_check():
    """Check the scalar constants in the proof using exact Fraction arithmetic."""
    for K in [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5), Fraction(10)]:
        lam = 3 * K
        assert lam >= 3
        assert lam * (lam - 1) >= 6 * K
        assert lam * lam <= 10 * (K ** 10)
        for M in range(3, 21):
            geom = sum(lam ** (1 - d) for d in range(3, M + 1))
            assert 2 * K * geom < Fraction(1, 3)
        t = Fraction(15, 2)
        near_coeff = Fraction(5, 2) * (t * Fraction(4, 225) + Fraction(1) / t)
        assert near_coeff == Fraction(2, 3)
        assert Fraction(4, 225) > Fraction(1, 100)
    print("[PASS] Exact rational algebraic inequality checks (5/5 K values)")


if __name__ == "__main__":
    test_exact_rational_proof_check()
    test_bipartite_level_decay()
    test_random_matrices()
    print("ALL_PASS")
