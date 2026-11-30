#!/usr/bin/env python3
"""
verify_m17_v2.py
----------------
Standalone numerical verification of:
  - Theorem 1 (Universal Amoeba Upper Bound) on the non-separable interior-origin
    benchmark symbol f(z1, z2) = z1 + z2 + t * (z1 * z2)^(-1) on disk and square.
  - Theorem 3 (Exact Amoeba Formula) on the non-separable positive-area
    half-plane symbol f(z1, z2) = z2 + c * z2^(-1) + z1 * z2 on disk and square.

Requirements:
    pip install numpy scipy

Usage:
    python3 verify_m17_v2.py
"""

import numpy as np
from scipy.optimize import minimize


def build_toeplitz_2d(symbol_terms, L, domain="disk"):
    R = int(np.ceil(L))
    pts = []
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if domain == "disk":
                if x * x + y * y <= L * L:
                    pts.append((x, y))
            elif domain == "square":
                if abs(x) <= L and abs(y) <= L:
                    pts.append((x, y))
            else:
                raise ValueError(f"Unknown domain: {domain}")
    idx = {p: i for i, p in enumerate(pts)}
    N = len(pts)
    T = np.zeros((N, N), dtype=np.complex128)
    for i, (x, y) in enumerate(pts):
        for (m1, m2), coeff in symbol_terms.items():
            j = idx.get((x - m1, y - m2))
            if j is not None:
                T[i, j] += coeff
    return T


def ronkin_function(symbol_terms, E, mu, n_grid=128):
    th = np.linspace(0.0, 2.0 * np.pi, n_grid, endpoint=False)
    t1, t2 = np.meshgrid(th, th, indexing="ij")
    z1 = np.exp(mu[0] + 1j * t1)
    z2 = np.exp(mu[1] + 1j * t2)
    val = np.full_like(z1, -E, dtype=np.complex128)
    for (m1, m2), coeff in symbol_terms.items():
        val += coeff * (z1 ** m1) * (z2 ** m2)
    return float(np.mean(np.log(np.maximum(np.abs(val), 1e-300))))


def amoeba_potential(symbol_terms, E, n_grid=128):
    res = minimize(
        lambda mu: ronkin_function(symbol_terms, E, mu, n_grid=n_grid),
        x0=np.zeros(2),
        method="Nelder-Mead",
        options={"xatol": 1e-6, "fatol": 1e-6},
    )
    return float(res.fun), res.x


def log_abs_det_per_site(T, E):
    N = T.shape[0]
    sign, logdet = np.linalg.slogdet(T - E * np.eye(N, dtype=np.complex128))
    if sign == 0:
        return -np.inf
    return float(logdet / N)


def exact_phi_theorem3(c, E):
    """Exact closed-form phi(E) = log max(|r1|, |r2|) for z2 + c/z2 - E = 0."""
    disc = np.sqrt(E * E - 4.0 * c + 0j)
    r1 = 0.5 * (E + disc)
    r2 = 0.5 * (E - disc)
    return float(np.log(max(abs(r1), abs(r2))))


def main():
    print("=== PART 1: Theorem 1 on f(z1, z2) = z1 + z2 + 0.5*(z1*z2)^(-1) ===")
    sym1 = {(1, 0): 1.0, (0, 1): 1.0, (-1, -1): 0.5}
    for E in [0.0 + 0.0j, 0.5 + 0.3j, 2.5 + 0.5j]:
        phi_E, mu_star = amoeba_potential(sym1, E, n_grid=128)
        print(f"\nE = {E} | phi(E) ≈ {phi_E:.6f} at mu* ≈ ({mu_star[0]:.4f}, {mu_star[1]:.4f})")
        for domain in ["disk", "square"]:
            for L in [6, 10, 14]:
                T = build_toeplitz_2d(sym1, L, domain=domain)
                val = log_abs_det_per_site(T, E)
                print(
                    f"  domain={domain:6s} L={L:2d} N_L={T.shape[0]:4d} | "
                    f"(1/N_L)log|det| = {val:.6f} | phi(E) - val = {phi_E - val:+.6f}"
                )

    print("\n=== PART 2: Theorem 3 on f(z1, z2) = z2 + 2*z2^(-1) + z1*z2 ===")
    c = 2.0
    sym3 = {(0, 1): 1.0, (0, -1): c, (1, 1): 1.0}
    for E in [3.5 + 0.0j, 1.0 + 1.5j, -4.0 + 0.5j]:
        phi_exact = exact_phi_theorem3(c, E)
        print(f"\nE = {E} | exact phi(E) = {phi_exact:.6f}")
        for domain in ["disk", "square"]:
            for L in [6, 10, 14]:
                T = build_toeplitz_2d(sym3, L, domain=domain)
                val = log_abs_det_per_site(T, E)
                print(
                    f"  domain={domain:6s} L={L:2d} N_L={T.shape[0]:4d} | "
                    f"(1/N_L)log|det| = {val:.6f} | err = {val - phi_exact:+.6f}"
                )


if __name__ == "__main__":
    main()
