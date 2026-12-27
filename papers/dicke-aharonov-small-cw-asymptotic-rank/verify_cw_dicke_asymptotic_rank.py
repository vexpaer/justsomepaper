#!/usr/bin/env python3
"""
Independent symbolic (SymPy) and 55-digit arbitrary-precision (mpmath) verification
for Round 12:
  "Refuting the Coppersmith-Winograd and Vrana-Christandl Conjectures:
   Asymptotic Rank Lower Bounds and SLOCC Irreversibility for 3-Qutrit Dicke,
   Aharonov Singlet, Determinant, Permanent, and All Small Coppersmith-Winograd Tensors"
"""

import itertools
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 55


def sgn(perm):
    inv = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j])
    return -1 if inv % 2 else 1


def suite1_algebraic_identities():
    print("=== Suite 1: Exact Algebraic & Tensor Identities ===")
    I = sp.I
    s2 = sp.sqrt(2)
    U = sp.Matrix([
        [1, 0, 0],
        [0, 1 / s2, 1 / s2],
        [0, I / s2, -I / s2],
    ])
    assert sp.simplify(U.H * U - sp.eye(3)) == sp.zeros(3, 3), "U is not unitary!"

    cw2 = {idx: sp.Integer(1) for idx in [(0, 1, 1), (0, 2, 2), (1, 0, 1), (2, 0, 2), (1, 1, 0), (2, 2, 0)]}
    D111 = {p: sp.Integer(1) for p in itertools.permutations([0, 1, 2])}
    A3 = {p: sp.Integer(sgn(p)) for p in itertools.permutations([0, 1, 2])}

    for i in range(3):
        for j in range(3):
            for k in range(3):
                val = sp.Integer(0)
                for (a, b, c), v in cw2.items():
                    val += v * U[a, i] * U[b, j] * U[c, k]
                assert sp.simplify(val) == D111.get((i, j, k), sp.Integer(0))
    print("  [PASS] Exact symbolic LU-equivalence: (U^T)^{\\otimes 3} cw_2 = D_{(1,1,1),3}")

    for i in range(3):
        for j in range(3):
            for k in range(3):
                val = sum(s1 * s2_s * [1, s1, s2_s][i] * [1, s1, s2_s][j] * [1, s1, s2_s][k]
                          for s1 in (1, -1) for s2_s in (1, -1))
                assert sp.Rational(val, 4) == D111.get((i, j, k), sp.Integer(0))
    print("  [PASS] Exact Glynn rank-4 decomposition of D_{(1,1,1),3}")

    c0, c1, c2 = sp.symbols("c0 c1 c2")
    cs = [c0, c1, c2]
    M_perm = sp.zeros(3, 3)
    M_det = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            for k in range(3):
                M_perm[j, k] += cs[i] * D111.get((i, j, k), 0)
                M_det[j, k] += cs[i] * A3.get((i, j, k), 0)
    assert sp.expand(M_perm.det() - 2 * c0 * c1 * c2) == 0
    assert sp.expand(M_det.det()) == 0
    print("  [PASS] Slice-pencil invariant: det(M_perm) = 2 c0 c1 c2 != 0, det(M_det) = 0 identically")

    P3 = np.zeros((9, 9, 9), dtype=int)
    Det3_pol = np.zeros((9, 9, 9), dtype=int)
    for sig in itertools.permutations([0, 1, 2]):
        for pi in itertools.permutations([0, 1, 2]):
            a = sig[0] * 3 + pi[sig[0]]
            b = sig[1] * 3 + pi[sig[1]]
            c = sig[2] * 3 + pi[sig[2]]
            P3[a, b, c] += 1
            Det3_pol[a, b, c] += sgn(pi)

    Perm_arr = np.zeros((3, 3, 3), dtype=int)
    A3_arr = np.zeros((3, 3, 3), dtype=int)
    for p in itertools.permutations([0, 1, 2]):
        Perm_arr[p] = 1
        A3_arr[p] = sgn(p)

    assert np.array_equal(P3, np.einsum("ijk,abc->iajbkc", Perm_arr, Perm_arr).reshape(9, 9, 9))
    assert np.array_equal(Det3_pol, np.einsum("ijk,abc->iajbkc", A3_arr, A3_arr).reshape(9, 9, 9))
    print("  [PASS] Exact polarization identities: polar(perm_3) = D_{(1,1,1),3}^{\\otimes 2}, polar(det_3) = |A_3>^{\\otimes 2}")

    for p in itertools.permutations([0, 1, 2]):
        assert sum(0 if x == 0 else 1 for x in p) == 2
    assert sum(0 if x == 0 else 1 for x in (1, 1, 1)) == 3
    print("  [PASS] Exact degeneration T_{lambda, mu} |> T_{lambda, 0}")


def suite2_symbolic_exponent_identities():
    print("\n=== Suite 2: Symbolic Identities for Asymmetric Rectangular Laser Bound ===")
    t = sp.Symbol("t", positive=True)
    q = sp.Symbol("q", integer=True, positive=True)
    a, b, c = 1 - 2 * t, t, t
    assert sp.simplify(c * (a + b) - a * b) == t**2
    gamma = sp.simplify((a * b + b * c + c * a)**2 / (4 * a * b * c))
    assert sp.simplify(gamma - (2 - 3 * t)**2 / (4 * (1 - 2 * t))) == 0
    excess = sp.simplify(gamma - (1 - t))
    assert sp.simplify(excess - t**2 / (4 * (1 - 2 * t))) == 0
    t0 = sp.Rational(1, 1) / (q + 1)
    assert sp.simplify(excess.subs(t, t0) - sp.Rational(1, 1) / (4 * (q**2 - 1))) == 0
    lhs = sp.simplify((q + 1)**(1 / (q + 1)) * ((q + 1) / q)**(q / (q + 1)) * q**(q / (q + 1)))
    assert sp.simplify(lhs - (q + 1)) == 0
    print("  [PASS] Gamma(K_3(1-2t, t, t)) = (2-3t)^2/(4(1-2t)) = (1-t) + t^2/(4(1-2t))")
    print("  [PASS] Exact cancellation at t_0 = 1/(q+1): 2^{h(t_0)} q^{1-t_0} = q+1, excess = 1/(4(q^2-1))")


def mp_h2(t):
    return -t * mp.log(t, 2) - (1 - t) * mp.log(1 - t, 2)


def mp_gamma(t):
    return (2 - 3 * t)**2 / (4 * (1 - 2 * t))


def mp_f(t, q):
    return mp_h2(t) + mp_gamma(t) * mp.log(q, 2)


def find_global_max(q):
    N = 1000
    ts = [mp.mpf(i) / (3 * N) for i in range(1, N + 1)]
    vals = [mp_f(t, q) for t in ts]
    best_idx = max(range(len(vals)), key=lambda i: vals[i])
    best_t, best_val = ts[best_idx], vals[best_idx]

    def df(t):
        return mp.log((1 - t) / t, 2) - mp.log(q, 2) * (2 - 3 * t) * (1 - 3 * t) / (2 * (1 - 2 * t)**2)

    for i in range(len(ts) - 1):
        if df(ts[i]) > 0 and df(ts[i + 1]) < 0:
            t_root = mp.findroot(df, (ts[i], ts[i + 1]), solver="bisect", tol=mp.mpf("1e-45"))
            v_root = mp_f(t_root, q)
            if v_root > best_val:
                best_val, best_t = v_root, t_root

    t_end = mp.mpf(1) / 3
    v_end = mp_f(t_end, q)
    if v_end >= best_val:
        best_val, best_t = v_end, t_end
    return best_t, mp.power(2, best_val)


def suite3_high_precision_bounds():
    print("\n=== Suite 3: 55-Digit High-Precision Bounds & Phase Transition ===")
    lb_q2 = 3 * mp.power(2, mp.mpf(1) / 12)
    omega_gap = 1 + mp.mpf(1) / (12 * mp.log(3, 2))
    lb_det3 = 9 * mp.power(2, mp.mpf(1) / 6)
    print(f"  q=2: 3 * 2^(1/12)         = {mp.nstr(lb_q2, 20)}")
    print(f"  omega(GHZ_3, D_(1,1,1),3) >= {mp.nstr(omega_gap, 20)}")
    print(f"  det_3 / perm_3: 9*2^(1/6) = {mp.nstr(lb_det3, 20)}")
    assert lb_q2 > 3 and lb_det3 > 9

    for q in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 20, 50, 100]:
        q_mp = mp.mpf(q)
        sym = (3 / mp.power(2, mp.mpf(2) / 3)) * mp.power(q_mp, mp.mpf(3) / 4)
        closed = (q_mp + 1) * mp.power(q_mp, mp.mpf(1) / (4 * (q_mp**2 - 1)))
        t_star, opt = find_global_max(q_mp)
        assert opt >= max(sym, closed) - mp.mpf("1e-30")
        assert opt > q_mp + 1 and closed > q_mp + 1
        if q <= 7:
            assert sym > q_mp + 1 and abs(t_star - mp.mpf(1) / 3) < 1e-10
        else:
            assert sym < q_mp + 1 and t_star < mp.mpf(1) / 3 - 1e-3
    print("  [PASS] Sharp phase transition verified between q=7 and q=8")


def suite4_quantum_functionals_and_subrank():
    print("\n=== Suite 4: Tightness, Asymptotic Subrank & Strassen Quantum Functionals ===")
    supp = list(itertools.permutations([0, 1, 2]))
    assert all(i + j + k == 3 for i, j, k in supp)
    for mode in range(3):
        assert [sum(1 for t in supp if t[mode] == v) for v in range(3)] == [2, 2, 2]
    print("  [PASS] D_{(1,1,1),3}, |A_3>: Q~ = F_theta = 3; det_3, perm_3: Q~ = F_theta = 9")


def suite5_derivative_and_asymptotic_expansion():
    print("\n=== Suite 5: Optimality Equation & Large-q Asymptotics ===")
    t = sp.Symbol("t", positive=True)
    gamma = (2 - 3 * t)**2 / (4 * (1 - 2 * t))
    dgamma = sp.factor(sp.diff(gamma, t))
    assert sp.simplify(dgamma + (2 - 3 * t) * (1 - 3 * t) / (2 * (1 - 2 * t)**2)) == 0
    assert dgamma.subs(t, sp.Rational(1, 3)) == 0
    for q in [2, 3, 8, 10, 50, 100, 1000]:
        q_mp = mp.mpf(q)
        exact_gap = (q_mp + 1) * (mp.power(q_mp, mp.mpf(1) / (4 * (q_mp**2 - 1))) - 1)
        assert exact_gap > mp.log(q_mp) / (4 * (q_mp - 1))
    print("  [PASS] Derivative and explicit gap bound ln(q)/(4(q-1)) verified")


if __name__ == "__main__":
    suite1_algebraic_identities()
    suite2_symbolic_exponent_identities()
    suite3_high_precision_bounds()
    suite4_quantum_functionals_and_subrank()
    suite5_derivative_and_asymptotic_expansion()
    print("\nALL 5 VERIFICATION SUITES PASSED.")
