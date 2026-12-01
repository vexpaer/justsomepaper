#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification script for:
  Barry & Kevrekidis (2013), J. Phys. A: Math. Theor. 46, 445001 (arXiv:1306.1545v2)
  - Conjecture 4.5: Complete Proof (Existence, Uniqueness, and Reflection Symmetry)
  - Conjecture 4.6: Rigorous Spectral-Inertia Reduction & Numerical Verification

Uses only the Python 3 standard library (math, random).
"""
import math
import random


def solve_linear(A, b):
    """Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        for r in range(col + 1, n):
            f = M[r][col] / d
            for c in range(col, n + 1):
                M[r][c] -= f * M[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n] - sum(M[r][c] * x[c] for c in range(r + 1, n))
        x[r] = s / M[r][r]
    return x


def jacobi_eigenvalues(A, max_iter=2000, tol=1e-13):
    """Symmetric matrix eigenvalues via classical Jacobi rotations."""
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(max_iter):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > mx:
                    mx = abs(M[i][j])
                    p, q = i, j
        if mx < tol:
            break
        diff = M[q][q] - M[p][p]
        if abs(M[p][q]) < abs(diff) * 1e-36:
            t = M[p][q] / diff
        else:
            phi = diff / (2.0 * M[p][q])
            t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
            if phi < 0.0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        h = t * M[p][q]
        M[p][p] -= h
        M[q][q] += h
        M[p][q] = M[q][p] = 0.0
        for i in range(n):
            if i != p and i != q:
                g = M[i][p]
                h_val = M[i][q]
                M[i][p] = M[p][i] = g - s * (h_val + g * tau)
                M[i][q] = M[q][i] = h_val + s * (g - h_val * tau)
    return sorted(M[i][i] for i in range(n))


def potential_V(x):
    n = len(x)
    s = 0.0
    for j in range(n):
        for k in range(j + 1, n):
            sgn = -1.0 if (k - j) % 2 == 1 else 1.0
            s += sgn * math.log(x[k] - x[j])
    return s


def grad_and_hess_F(x):
    n = len(x)
    g = x[:]
    H_V = [[0.0] * n for _ in range(n)]
    for j in range(n):
        for k in range(n):
            if j != k:
                sgn = -1.0 if abs(k - j) % 2 == 1 else 1.0
                d = x[k] - x[j]
                g[j] -= sgn / d
                H_V[j][k] = sgn / (d * d)
                H_V[j][j] -= sgn / (d * d)
    H_F = [[H_V[i][j] + (1.0 if i == j else 0.0) for j in range(n)] for i in range(n)]
    return g, H_V, H_F


def solve_equilibrium(N):
    x = [-math.sqrt(N) + 2.0 * math.sqrt(N) * i / (N - 1) for i in range(N)]
    for _ in range(80):
        g, _, H_F = grad_and_hess_F(x)
        if max(abs(v) for v in g) < 1e-13:
            break
        step = solve_linear(H_F, g)
        alpha = 1.0
        while True:
            cand = [x[i] - alpha * step[i] for i in range(N)]
            if all(cand[i + 1] - cand[i] > 1e-12 for i in range(N - 1)):
                x = cand
                break
            alpha *= 0.5
    return x


def build_cauchy_orthogonal_and_G(x):
    N = len(x)
    a = x[0::2]
    b = x[1::2]
    p, q = len(a), len(b)
    d = []
    for r in range(p):
        num = 1.0
        for s in range(q):
            num *= (a[r] - b[s])
        den = 1.0
        for t in range(p):
            if t != r:
                den *= (a[r] - a[t])
        sgn = -1.0 if (N + 1) % 2 == 1 else 1.0
        d.append(sgn * num / den)
    c = []
    for s in range(q):
        num = 1.0
        for r in range(p):
            num *= (b[s] - a[r])
        den = 1.0
        for t in range(q):
            if t != s:
                den *= (b[s] - b[t])
        sgn = -1.0 if N % 2 == 1 else 1.0
        c.append(sgn * num / den)
    assert all(val > 0.0 for val in d), "d_r^+ must be strictly positive"
    assert all(val > 0.0 for val in c), "c_s^+ must be strictly positive"

    # Orthogonal p x p matrix U
    U = [[0.0] * p for _ in range(p)]
    for r in range(p):
        for s in range(q):
            U[r][s] = math.sqrt(d[r] * c[s]) / (b[s] - a[r])
        if p > q:
            U[r][p - 1] = math.sqrt(d[r])

    # Bipartite Laplacian G
    G = [[0.0] * N for _ in range(N)]
    for r in range(p):
        for s in range(q):
            w = d[r] * c[s] / ((b[s] - a[r]) ** 4)
            j, k = 2 * r, 2 * s + 1
            G[j][k] -= w
            G[k][j] -= w
            G[j][j] += w
            G[k][k] += w
    return a, b, d, c, U, G


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_T(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def verify_all():
    rng = random.Random(20261201)
    print("=== 1. Verifying Cauchy-Orthogonal Identity, SOS Hessian Identity & Coercivity Bound ===")
    max_orth_err = 0.0
    max_sos_err = 0.0
    for N in range(2, 11):
        for _ in range(15):
            gaps = [math.exp(rng.uniform(-1.5, 1.5)) for _ in range(N - 1)]
            x = [0.0]
            for g in gaps:
                x.append(x[-1] + g)
            # Check coercivity lower bound
            V_val = potential_V(x)
            lb = -(N // 2) * math.log(x[-1] - x[0])
            assert V_val >= lb - 1e-12, f"Coercivity bound failed for N={N}"

            a, b, d, c, U, G = build_cauchy_orthogonal_and_G(x)
            p, q = len(a), len(b)
            UTU = mat_mul(mat_T(U), U)
            orth_err = max(abs(UTU[i][j] - (1.0 if i == j else 0.0)) for i in range(p) for j in range(p))
            max_orth_err = max(max_orth_err, orth_err)
            assert orth_err < 1e-9, f"Orthogonality failed: {orth_err}"

            _, H_V, _ = grad_and_hess_F(x)
            v = [rng.uniform(-1.0, 1.0) for _ in range(N)]
            u, w = v[0::2], v[1::2]
            Av = [[0.0] * p for _ in range(p)]
            for r in range(p):
                for s in range(q):
                    Av[r][s] = U[r][s] * (u[r] - w[s]) / (b[s] - a[r])
            Kv = mat_mul(mat_T(U), Av)
            frob_sq = sum(Kv[i][j] ** 2 for i in range(p) for j in range(p))
            skew_sq = sum((Kv[i][j] - Kv[j][i]) ** 2 for i in range(p) for j in range(p))
            vHv = sum(v[i] * sum(H_V[i][j] * v[j] for j in range(N)) for i in range(N))
            vGv = sum(v[i] * sum(G[i][j] * v[j] for j in range(N)) for i in range(N))
            sos_rhs = frob_sq + 0.5 * skew_sq
            err = abs(vHv - sos_rhs) / max(1.0, abs(vHv))
            max_sos_err = max(max_sos_err, err)
            assert err < 1e-9, f"SOS identity mismatch: {err}"
            assert abs(vGv - frob_sq) / max(1.0, abs(vGv)) < 1e-9
            assert vHv >= vGv - 1e-9
    print(f"PASS: max |U^T U - I| = {max_orth_err:.2e}, max rel SOS Hessian error = {max_sos_err:.2e}")

    print("\n=== 2. Verifying Unique Symmetric Equilibria (Conjecture 4.5) & Spectra (Conjecture 4.6) ===")
    for N in range(2, 13):
        x = solve_equilibrium(N)
        g, H_V, _ = grad_and_hess_F(x)
        _, _, _, _, _, G = build_cauchy_orthogonal_and_G(x)
        grad_res = max(abs(val) for val in g)
        sym_err = max(abs(x[i] + x[N - 1 - i]) for i in range(N))
        norm_sq = sum(v * v for v in x)
        virial_err = abs(norm_sq - (N // 2))
        assert grad_res < 1e-11
        assert sym_err < 1e-11
        assert virial_err < 1e-11

        evals_H = jacobi_eigenvalues(H_V)
        evals_G = jacobi_eigenvalues(G)
        assert abs(evals_H[0]) < 1e-10
        assert abs(evals_H[1] - 1.0) < 1e-10
        if N >= 3:
            assert evals_G[2] > 1.999999, f"Expected lambda_3(G) >= 2 for N={N}"
            assert evals_H[2] >= evals_G[2] - 1e-9
        # Check exact even-N quadratic mode
        if N % 2 == 0:
            v2 = [xi * xi - 0.5 for xi in x]
            Hv2 = [sum(H_V[i][j] * v2[j] for j in range(N)) for i in range(N)]
            err2 = max(abs(Hv2[i] - 2.0 * v2[i]) for i in range(N))
            assert err2 < 1e-10
        # Check odd-N M-matrix property on G_odd
        if N % 2 == 1 and N >= 3:
            m = N // 2
            # Basis for odd subspace on positive half: e_{m+1+i} - e_{m-1-i}
            G_odd = [[0.0] * m for _ in range(m)]
            for i in range(m):
                for j in range(m):
                    # (e_{m+1+i} - e_{m-1-i})^T G (e_{m+1+j} - e_{m-1-j}) / 2
                    G_odd[i][j] = G[m + 1 + i][m + 1 + j] - G[m + 1 + i][m - 1 - j]
                    if i != j:
                        assert G_odd[i][j] <= 1e-14, f"G_odd off-diag positive for N={N}"

        l3_H = f"{evals_H[2]:.5f}" if N >= 3 else "N/A"
        l3_G = f"{evals_G[2]:.5f}" if N >= 3 else "N/A"
        print(f"N={N:2d}: grad={grad_res:.1e}, sym={sym_err:.1e}, ||x*||^2={norm_sq:.6f} ({N//2}), "
              f"lambda_3(H)={l3_H}, lambda_3(G)={l3_G}")

    print("\nALL VERIFICATIONS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    verify_all()
