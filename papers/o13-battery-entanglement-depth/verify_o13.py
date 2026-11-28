#!/usr/bin/env python3
"""Reproducible numerical verification script for Open Quantum Problem O13.

Verifies:
1. The Margolus-Levitin trigonometric inequality cos(x) >= 1 - (2/pi)*(x + sin(x)).
2. Balanced cluster-flip saturating Hamiltonians H_m for N = 1..6 and all 1 <= k <= N
   by exact matrix exponentiation (checking complete charging, entanglement depth,
   Delta H, E_c, and eta = 1 / sqrt(ceil(N / k))).
"""
import math
import numpy as np
from scipy.linalg import expm


def check_ml_trig():
    xs = np.linspace(0.0, 200.0, 2_000_000)
    vals = np.cos(xs) - (1.0 - (2.0 / np.pi) * (xs + np.sin(xs)))
    min_val = float(np.min(vals))
    assert min_val >= -1e-15, f"ML trig inequality violated: {min_val}"
    print(f"[PASS] ML trig inequality min on [0, 200]: {min_val:.3e}")


def build_cluster_flip_hamiltonian(N: int, k: int, T: float = 1.0) -> np.ndarray:
    m = math.ceil(N / k)
    blocks = [[i for i in range(N) if i % m == alpha] for alpha in range(m)]
    assert all(1 <= len(b) <= k for b in blocks)
    g = math.pi / (2.0 * T)
    dim = 1 << N
    H = np.zeros((dim, dim), dtype=complex)
    for x in range(dim):
        bits_x = [(x >> i) & 1 for i in range(N)]
        for alpha in range(m):
            blk = blocks[alpha]
            vals = [bits_x[i] for i in blk]
            if all(v == 0 for v in vals) or all(v == 1 for v in vals):
                y = x
                for i in blk:
                    y ^= (1 << i)
                H[x, y] += g
    assert np.allclose(H, H.conj().T), "H is not Hermitian"
    return H


def check_cluster_flip_exact():
    T = 1.0
    for N in range(1, 7):
        dim = 1 << N
        psi0 = np.zeros(dim, dtype=complex)
        psi0[0] = 1.0
        psi_up = np.zeros(dim, dtype=complex)
        psi_up[-1] = 1.0
        for k in range(1, N + 1):
            m = math.ceil(N / k)
            H = build_cluster_flip_hamiltonian(N, k, T)
            psiT = expm(-1j * H * T) @ psi0
            overlap = abs(np.vdot(psi_up, psiT))
            assert abs(overlap - 1.0) < 1e-12, f"Incomplete charging for N={N}, k={k}: {overlap}"
            E0 = float(np.min(np.linalg.eigvalsh(H)))
            expH = float(np.real(np.vdot(psi0, H @ psi0)))
            Ec = expH - E0
            varH = float(np.real(np.vdot(psi0, (H @ H) @ psi0))) - expH ** 2
            DeltaH = math.sqrt(varH)
            tau_MT = math.pi / (2.0 * DeltaH)
            tau_ML = math.pi / (2.0 * Ec)
            eta = max(tau_MT, tau_ML) / T
            expected_eta = 1.0 / math.sqrt(m)
            assert abs(eta - expected_eta) < 1e-12, (
                f"Mismatch for N={N}, k={k}: eta={eta} vs {expected_eta}"
            )
    print("[PASS] Exact matrix-exponential saturation verified for all N=1..6, 1<=k<=N.")


if __name__ == "__main__":
    check_ml_trig()
    check_cluster_flip_exact()
