#!/usr/bin/env python3
"""
Reproducible numerical verification for Open Quantum Problem A37:
Carleman convergence for nonresonant quadratic ODEs in the Siegel domain.

Verifies:
1. Siegel-Poschel tree denominator product bound (Theorem 2.3)
2. Exact Carleman intertwining C_k V_k = V_k D_k and inversion V_k W_k = I
3. Block norm bounds ||Psi_m|| <= R^(m-1) and ||W_{a,b}|| <= (3/2)^a (6R)^(b-a)
4. Propagator bound ||(exp(C_k tau))_{1,k}|| <= 2 (6R)^(k-1)
5. Full Carleman truncation error bound on:
   - Case A: Purely imaginary coupled N=2 golden-ratio Siegel system (Q = I)
   - Case B: Coupled N=3 mixed dissipative-oscillatory Siegel system (non-normal Q != I)
"""

import itertools
import numpy as np
from scipy.linalg import expm
from scipy.integrate import solve_ivp


def gen_trees(m):
    if m == 1:
        yield ("L",)
        return
    for left in range(1, m):
        for tl in gen_trees(left):
            for tr in gen_trees(m - left):
                yield ("N", tl, tr)


def comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(1, total - parts + 2):
        for rest in comps(total - x, parts - 1):
            yield (x,) + rest


def kron_id_sum(A, j):
    N = A.shape[0]
    res = np.zeros((N**j, N**j), dtype=complex)
    for r in range(j):
        term = np.array([[1.0]], dtype=complex)
        for p in range(j):
            term = np.kron(term, A if p == r else np.eye(N, dtype=complex))
        res += term
    return res


def kron_F2_sum(F2, j):
    N = F2.shape[0]
    res = np.zeros((N**j, N**(j + 1)), dtype=complex)
    for r in range(j):
        term = np.array([[1.0]], dtype=complex)
        for p in range(j):
            term = np.kron(term, F2 if p == r else np.eye(N, dtype=complex))
        res += term
    return res


def empirical_diophantine_Delta(lams, nu, max_deg=14):
    N = len(lams)
    min_scaled = float("inf")
    for deg in range(2, max_deg + 1):
        # all weak compositions of deg into N parts
        for bars in itertools.combinations_with_replacement(range(N), deg):
            alpha = np.bincount(bars, minlength=N)
            s_lam = np.dot(alpha, lams)
            for i in range(N):
                d = abs(lams[i] - s_lam)
                scaled = d * ((deg - 1) ** nu)
                if scaled < min_scaled:
                    min_scaled = scaled
    return min_scaled * 0.999


def verify_system(name, lams, Q, F2t, s, nu, x0_tilde, T, k_max):
    print(f"\n==================== {name} ====================")
    N = len(lams)
    Delta = empirical_diophantine_Delta(lams, nu, max_deg=12 if N == 3 else 18)
    norm_Q = np.linalg.norm(Q, 2)
    norm_F2t = np.linalg.norm(F2t, 2)
    R = (2.0 ** (3 * nu + 3)) * s * norm_F2t / Delta
    print(f"N={N}, s={s}, nu={nu}, empirical Delta={Delta:.6f}")
    print(f"||Q||={norm_Q:.4f}, ||F2t||={norm_F2t:.4e}, R={R:.4e}, 6R={6*R:.4e}")

    # 1. Verify Siegel-Poschel tree bound on m = 2..5
    bound_base = (2.0 ** (3 * nu + 1)) / Delta
    max_tree_ratio = 0.0
    rng = np.random.default_rng(12345)
    for m in range(2, 6):
        for t in gen_trees(m):
            def eval_labeled(tr, it):
                if tr[0] == "L":
                    h = next(it)
                    return 1.0, lams[h]
                pl, sl = eval_labeled(tr[1], it)
                pr, sr = eval_labeled(tr[2], it)
                h = next(it)
                d = abs(lams[h] - (sl + sr))
                return pl * pr / d, sl + sr

            total_nodes = 2 * m - 1
            samples = (
                list(itertools.product(range(N), repeat=total_nodes))
                if N**total_nodes <= 512
                else [rng.integers(0, N, size=total_nodes) for _ in range(200)]
            )
            for lab in samples:
                prod_inv, _ = eval_labeled(t, iter(lab))
                max_tree_ratio = max(max_tree_ratio, prod_inv / (bound_base ** (m - 1)))
    print(f"Siegel-Poschel tree bound max ratio (<= 1): {max_tree_ratio:.4e}")
    assert max_tree_ratio <= 1.0

    # 2. Build Psi_m, Phi_m, C_k, D_k, V_k, W_k
    A1 = np.diag(lams)
    Psi = {1: np.eye(N, dtype=complex)}
    for m in range(2, k_max + 1):
        rhs = np.zeros((N, N**m), dtype=complex)
        for m1 in range(1, m):
            rhs += F2t @ np.kron(Psi[m1], Psi[m - m1])
        P = np.zeros((N, N**m), dtype=complex)
        for idx_tuple in itertools.product(range(N), repeat=m):
            col = 0
            for v in idx_tuple:
                col = col * N + v
            s_lam = sum(lams[v] for v in idx_tuple)
            for i in range(N):
                P[i, col] = -rhs[i, col] / (lams[i] - s_lam)
        Psi[m] = P

    Phi = {1: np.eye(N, dtype=complex)}
    for m in range(2, k_max + 1):
        acc = np.zeros((N, N**m), dtype=complex)
        for r in range(2, m + 1):
            comp_sum = np.zeros((N**r, N**m), dtype=complex)
            for c in comps(m, r):
                prod = Phi[c[0]]
                for p in c[1:]:
                    prod = np.kron(prod, Phi[p])
                comp_sum += prod
            acc -= Psi[r] @ comp_sum
        Phi[m] = acc

    offsets = [0]
    for j in range(1, k_max + 1):
        offsets.append(offsets[-1] + N**j)
    dim = offsets[-1]
    Ck = np.zeros((dim, dim), dtype=complex)
    Dk = np.zeros((dim, dim), dtype=complex)
    Vk = np.zeros((dim, dim), dtype=complex)
    Wk = np.zeros((dim, dim), dtype=complex)

    for j in range(1, k_max + 1):
        Aj = kron_id_sum(A1, j)
        Ck[offsets[j - 1]:offsets[j], offsets[j - 1]:offsets[j]] = Aj
        Dk[offsets[j - 1]:offsets[j], offsets[j - 1]:offsets[j]] = Aj
        if j < k_max:
            Bj = kron_F2_sum(F2t, j)
            Ck[offsets[j - 1]:offsets[j], offsets[j]:offsets[j + 1]] = Bj

    for a in range(1, k_max + 1):
        for b in range(a, k_max + 1):
            Vab = np.zeros((N**a, N**b), dtype=complex)
            Wab = np.zeros((N**a, N**b), dtype=complex)
            for c in comps(b, a):
                pv, pw = Psi[c[0]], Phi[c[0]]
                for p in c[1:]:
                    pv = np.kron(pv, Psi[p])
                    pw = np.kron(pw, Phi[p])
                Vab += pv
                Wab += pw
            Vk[offsets[a - 1]:offsets[a], offsets[b - 1]:offsets[b]] = Vab
            Wk[offsets[a - 1]:offsets[a], offsets[b - 1]:offsets[b]] = Wab

    err_int = np.linalg.norm(Ck @ Vk - Vk @ Dk)
    err_inv = np.linalg.norm(Vk @ Wk - np.eye(dim))
    print(f"||Ck Vk - Vk Dk|| = {err_int:.3e}, ||Vk Wk - I|| = {err_inv:.3e}")
    assert err_int < 1e-13 and err_inv < 1e-13

    for m in range(1, k_max + 1):
        assert np.linalg.norm(Psi[m], 2) <= R ** (m - 1) + 1e-15
        assert np.linalg.norm(Phi[m], 2) <= 1.5 * ((6 * R) ** (m - 1)) + 1e-15
    for a in range(1, k_max + 1):
        for b in range(a, k_max + 1):
            Wab = Wk[offsets[a - 1]:offsets[a], offsets[b - 1]:offsets[b]]
            assert np.linalg.norm(Wab, 2) <= (1.5**a) * ((6 * R) ** (b - a)) + 1e-15

    E_tau = expm(Ck * T)
    prop_1k = E_tau[0:N, offsets[k_max - 1]:offsets[k_max]]
    n_prop = np.linalg.norm(prop_1k, 2)
    b_prop = 2.0 * ((6 * R) ** (k_max - 1))
    print(f"||(exp(Ck*T))_(1,{k_max})|| = {n_prop:.3e} <= {b_prop:.3e}")
    assert n_prop <= b_prop + 1e-15

    # 3. Integrate exact ODE and compare against Carleman truncation in physical coordinates x = Q x_tilde
    sol = solve_ivp(
        lambda t, y: A1 @ y + F2t @ np.kron(y, y),
        [0, T],
        x0_tilde,
        rtol=1e-13,
        atol=1e-14,
        dense_output=True,
    )
    ts = np.linspace(0, T, 200)
    x_max = max(np.linalg.norm(sol.sol(t)) for t in ts)
    R_siegel = 6 * R * x_max
    print(f"M = sup ||Q^-1 x(t)|| = {x_max:.6f}, R_Siegel = {R_siegel:.4e}")
    assert R_siegel < 1.0

    for k in range(1, k_max + 1):
        dim_k = offsets[k]
        blocks = [x0_tilde]
        for _ in range(2, k + 1):
            blocks.append(np.kron(blocks[-1], x0_tilde))
        y0_k = np.concatenate(blocks)
        yT_tilde = (expm(Ck[:dim_k, :dim_k] * T) @ y0_k)[:N]
        err_phys = np.linalg.norm(Q @ (sol.sol(T) - yT_tilde))
        bound = 2 * k * T * norm_Q * norm_F2t * (x_max**2) * (R_siegel ** (k - 1))
        print(f"  k={k}: actual_err={err_phys:.3e}, thm_bound={bound:.3e}")
        assert err_phys <= bound


if __name__ == "__main__":
    # Case A: Purely imaginary golden-ratio coupled N=2 Siegel system
    phi = (1.0 + np.sqrt(5.0)) / 2.0
    lams_A = np.array([1j, -1j * phi], dtype=complex)
    F2t_A = 1e-4 * np.array([[0.3, 0.5, -0.2, 0.4], [-0.4, 0.2, 0.6, -0.3]], dtype=complex)
    verify_system(
        "Case A: Purely Imaginary Golden-Ratio Siegel System (N=2)",
        lams_A,
        np.eye(2, dtype=complex),
        F2t_A,
        s=2,
        nu=1.0,
        x0_tilde=np.array([0.4 + 0.1j, -0.3 + 0.2j], dtype=complex),
        T=5.0,
        k_max=6,
    )

    # Case B: Coupled N=3 mixed dissipative-oscillatory Siegel system with non-normal Q
    lams_B = np.array([1j, -1j * np.sqrt(2.0), -0.1 + 1j * np.sqrt(3.0)], dtype=complex)
    Q_B = np.array([[1.0, 0.3, -0.2], [0.0, 1.0, 0.4], [0.1, -0.2, 1.0]], dtype=complex)
    rng = np.random.default_rng(7)
    F2t_B = 1e-5 * (rng.normal(size=(3, 9)) + 1j * rng.normal(size=(3, 9)))
    verify_system(
        "Case B: Mixed Dissipative-Oscillatory Non-Normal Siegel System (N=3)",
        lams_B,
        Q_B,
        F2t_B,
        s=3,
        nu=2.0,
        x0_tilde=np.array([0.3, -0.2 + 0.1j, 0.25j], dtype=complex),
        T=3.0,
        k_max=4,
    )
    print("\nALL A37 VERIFICATION CHECKS PASSED!")
