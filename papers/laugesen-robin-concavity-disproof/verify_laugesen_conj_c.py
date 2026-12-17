#!/usr/bin/env python3
"""
Independent symbolic and numerical verification for the disproof of
Laugesen's Conjecture C (J. Math. Phys. 60, 121507 (2019), arXiv:1905.07658):
"For convex bounded domains Omega, lambda_2(Omega; alpha) is concave in alpha > 0."

Verifies:
1. Exact symbolic ODE solution w(x), boundary conditions, orthogonality, and
   the exact closed-form asymptotic constant C_0 = (pi^2 + 21) / (6 * pi^4).
2. Exact Fourier series identity sum_{m>=1} (4m^2+1)^2/(4m^2-1)^5 = 1/2 - pi^2(pi^2+21)/768.
3. Convergence of 1D Sturm-Liouville second derivative lambda_2''(delta; 0) / ((n-1)^2 delta^2) -> C_0
   for dimensions n = 2, 3, 4.
4. Mesh-refined 2D P1 finite-element verification on the concrete convex right trapezoid
   Omega = {(x,y) : 0 < x < 1, 0 < y < 0.10 - 0.08*x} (eps=0.10, delta=0.80),
   confirming strict convexity lambda_2(a0) + lambda_2(a2) - 2*lambda_2(a1) > 0
   at positive Robin parameters a0 < a1 < a2.
"""

import numpy as np
import sympy as sp
from scipy.linalg import eigh
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh


def verify_symbolic():
    print("=== 1. Exact Symbolic Verification (SymPy) ===")
    x = sp.Symbol('x', real=True)
    m = sp.Symbol('m', integer=True, positive=True)
    pi = sp.pi

    u1 = sp.sqrt(2) * sp.cos(pi * x)
    w = sp.sqrt(2) * (pi * (2*x - 1) * sp.cos(pi*x) + (2*pi**2*x*(x - 1) - 2) * sp.sin(pi*x)) / (8 * pi**3)

    ode_res = sp.simplify(-sp.diff(w, x, 2) - pi**2 * w + (x - sp.Rational(1, 2)) * u1)
    assert ode_res == 0, f"ODE residual nonzero: {ode_res}"

    dw0 = sp.simplify(sp.diff(w, x).subs(x, 0))
    dw1 = sp.simplify(sp.diff(w, x).subs(x, 1))
    assert dw0 == 0 and dw1 == 0, f"BC nonzero: w'(0)={dw0}, w'(1)={dw1}"

    orth = sp.simplify(sp.integrate(w * u1, (x, 0, 1)))
    assert orth == 0, f"Orthogonality failed: {orth}"

    I_val = sp.simplify(8 * sp.integrate(x * u1 * w, (x, 0, 1)))
    C0 = (pi**2 + 21) / (6 * pi**4)
    assert sp.simplify(I_val - C0) == 0, f"Integral mismatch: {I_val} vs {C0}"

    S = sp.simplify(sp.summation((4*m**2 + 1)**2 / (4*m**2 - 1)**5, (m, 1, sp.oo)))
    C0_series = sp.simplify(64 / pi**6 * (1 - 2 * S))
    assert sp.simplify(C0_series - C0) == 0, f"Series mismatch: {C0_series} vs {C0}"

    print(f"  ODE residual        : {ode_res}")
    print(f"  Neumann BCs         : w'(0) = {dw0}, w'(1) = {dw1}")
    print(f"  Orthogonality       : int_0^1 w u_1 dx = {orth}")
    print(f"  Exact C_0           : {C0} = {float(C0.evalf()):.10f}")
    print(f"  Fourier series S    : {S} = {float(S.evalf()):.10f}")
    print("  ALL SYMBOLIC CHECKS PASSED.\n")
    return float(C0.evalf())


def verify_1d_limit(C0_num):
    print("=== 2. 1D Sturm-Liouville Limit Verification (n = 2, 3, 4) ===")
    N = 250
    x = np.linspace(0.0, 1.0, N)
    dx = x[1] - x[0]

    for n in [2, 3, 4]:
        ratios = []
        for delta in [0.10, 0.05, 0.02, 0.01]:
            h = 1.0 - delta * x
            wM = h**(n - 1)
            wB = 2.0 * (n - 1) * h**(n - 2)
            K = np.zeros((N, N)); M = np.zeros((N, N)); B = np.zeros((N, N))
            for i in range(N - 1):
                km = 0.5 * (wM[i] + wM[i+1])
                K[i:i+2, i:i+2] += (km / dx) * np.array([[1.0, -1.0], [-1.0, 1.0]])
                m0, m1 = wM[i], wM[i+1]
                M[i:i+2, i:i+2] += dx * np.array([[m0/4 + m1/12, (m0+m1)/12], [(m0+m1)/12, m0/12 + m1/4]])
                b0, b1 = wB[i], wB[i+1]
                B[i:i+2, i:i+2] += dx * np.array([[b0/4 + b1/12, (b0+b1)/12], [(b0+b1)/12, b0/12 + b1/4]])
            vals, vecs = eigh(K, M)
            Bu2 = B @ vecs[:, 1]
            b2k = vecs.T @ Bu2
            l2pp = sum(2.0 * (b2k[k]**2) / (vals[1] - vals[k]) for k in range(N) if k != 1)
            ratios.append(l2pp / (delta**2 * (n - 1)**2))
        print(f"  n={n} | delta=0.10,0.05,0.02,0.01 -> {[round(r, 6) for r in ratios]} (limit {C0_num:.6f})")
        assert abs(ratios[-1] - C0_num) < 2e-3, f"Limit mismatch for n={n}"
    print("  ALL 1D LIMIT CHECKS PASSED.\n")


def make_trapezoid_mesh(eps, delta, nx, ny):
    xs = np.linspace(0.0, 1.0, nx + 1)
    ts = np.linspace(0.0, 1.0, ny + 1)
    pts = []
    idx = np.zeros((nx + 1, ny + 1), dtype=int)
    cnt = 0
    for i, x in enumerate(xs):
        hx = eps * (1.0 - delta * x)
        for j, t in enumerate(ts):
            pts.append([x, t * hx])
            idx[i, j] = cnt
            cnt += 1
    pts = np.array(pts)
    simplices = []
    for i in range(nx):
        for j in range(ny):
            a, b, c, d = idx[i, j], idx[i+1, j], idx[i+1, j+1], idx[i, j+1]
            simplices.append([a, b, c])
            simplices.append([a, c, d])
    bedges = (
        [[idx[i, 0], idx[i+1, 0]] for i in range(nx)] +
        [[idx[nx, j], idx[nx, j+1]] for j in range(ny)] +
        [[idx[i, ny], idx[i-1, ny]] for i in range(nx, 0, -1)] +
        [[idx[0, j], idx[0, j-1]] for j in range(ny, 0, -1)]
    )
    return pts, np.array(simplices), np.array(bedges)


def assemble_2d_fem(pts, simplices, bedges):
    n = len(pts)
    K = lil_matrix((n, n)); M = lil_matrix((n, n)); B = lil_matrix((n, n))
    for s in simplices:
        p = pts[s]
        x1, y1 = p[0]; x2, y2 = p[1]; x3, y3 = p[2]
        area = 0.5 * abs((x2 - x1)*(y3 - y1) - (x3 - x1)*(y2 - y1))
        b = np.array([y2 - y3, y3 - y1, y1 - y2]) / (2.0 * area)
        c = np.array([x3 - x2, x1 - x3, x2 - x1]) / (2.0 * area)
        Ke = area * (np.outer(b, b) + np.outer(c, c))
        Me = (area / 12.0) * (np.ones((3, 3)) + np.eye(3))
        for a in range(3):
            for bb in range(3):
                K[s[a], s[bb]] += Ke[a, bb]
                M[s[a], s[bb]] += Me[a, bb]
    for e in bedges:
        Le = np.linalg.norm(pts[e[1]] - pts[e[0]])
        Be = (Le / 6.0) * np.array([[2.0, 1.0], [1.0, 2.0]])
        for a in range(2):
            for bb in range(2):
                B[e[a], e[bb]] += Be[a, bb]
    return K.tocsr(), M.tocsr(), B.tocsr()


def verify_2d_trapezoid():
    print("=== 3. 2D Convex Trapezoid FEM Mesh-Refinement Verification ===")
    eps, delta = 0.10, 0.80
    alphas = [0.002, 0.004, 0.006]
    for (nx, ny) in [(60, 8), (100, 12), (140, 16)]:
        pts, simplices, bedges = make_trapezoid_mesh(eps, delta, nx, ny)
        K, M, B = assemble_2d_fem(pts, simplices, bedges)
        lams = []
        slopes = []
        for a in alphas:
            vals, vecs = eigsh(K + a * B, k=3, M=M, sigma=-1e-3, which='LM')
            order = np.argsort(vals)
            vals, vecs = vals[order], vecs[:, order]
            u2 = vecs[:, 1] / np.sqrt(vecs[:, 1] @ (M @ vecs[:, 1]))
            lams.append(float(vals[1]))
            slopes.append(float(u2 @ (B @ u2)))
        sec_diff = lams[0] + lams[2] - 2.0 * lams[1]
        est_pp = sec_diff / (0.002**2)
        print(
            f"  mesh {nx:3d}x{ny:2d} ({len(pts):4d} nodes) | "
            f"lam2 = [{lams[0]:.6f}, {lams[1]:.6f}, {lams[2]:.6f}] | "
            f"sec_diff = {sec_diff:+.6e} (lam2'' ~ {est_pp:+.4f}) | "
            f"slopes = [{slopes[0]:.5f}, {slopes[1]:.5f}, {slopes[2]:.5f}]"
        )
        assert sec_diff > 0, "Expected strictly positive second difference!"
        assert slopes[0] < slopes[1] < slopes[2], "Expected strictly increasing slope!"
    print("  ALL 2D FEM CHECKS PASSED.\n")


if __name__ == "__main__":
    C0_num = verify_symbolic()
    verify_1d_limit(C0_num)
    verify_2d_trapezoid()
    print("ALL VERIFICATIONS SUCCEEDED.")
