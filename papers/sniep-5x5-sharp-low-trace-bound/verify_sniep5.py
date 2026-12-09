#!/usr/bin/env python3
"""
Independent symbolic and numerical verification for:
  "The Sharp Low-Trace Spectral Bound for the 5x5 Symmetric Nonnegative
   Inverse Eigenvalue Problem"

Verifies:
  1. Exhaustive enumeration of all 5-vertex connected non-bipartite graphs
     with connected complement (proving only C_5, 3 leaf-bearing graphs,
     and the House graph exist).
  2. Exact symbolic identities for the extremal 1-loop C_5 family A*(S):
     characteristic polynomial, exact spectrum (1, t*, t*, S-1/2-t*, -1/2-t*),
     nonnegativity of entries for all S in [0, 1/2), and exact equality
     3*arccos(t*) + 2*arccos(sqrt(t*(t*-S)/(1-S))) = 2*pi.
  3. Symbolic proof of the Schur-complement inequality establishing strict
     joint convexity of f(x, y) = arccos(sqrt(g(x)g(y))) on [0, t)^2.
  4. Numerical Hessian eigenvalue check of f(x, y) and global simplex check
     of Phi_t(d) <= 2*pi on Delta_S.
  5. Unconstrained 15-variable optimization stress test maximizing lambda_3(A)
     over K_S = {A = A^T >= 0, lambda_1(A) = 1, tr(A) = S} across S in [0, 1/2).
"""

import itertools
import math
import numpy as np
import sympy as sp
from scipy.optimize import minimize


def verify_graph_classification():
    print("=== 1. Exhaustive 5-Vertex Graph Classification ===")
    edges_all = list(itertools.combinations(range(5), 2))

    def is_connected(adj):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return len(seen) == 5

    def is_bipartite(adj):
        color = {}
        for start in range(5):
            if start in color:
                continue
            color[start] = 0
            stack = [start]
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v not in color:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
        return True

    def canonical_form(edge_set):
        best = None
        for perm in itertools.permutations(range(5)):
            mapped = tuple(sorted(
                (min(perm[u], perm[v]), max(perm[u], perm[v]))
                for u, v in edge_set
            ))
            if best is None or mapped < best:
                best = mapped
        return best

    surviving = {}
    for mask in range(1 << 10):
        e_set = [edges_all[i] for i in range(10) if (mask >> i) & 1]
        c_set = [edges_all[i] for i in range(10) if not ((mask >> i) & 1)]
        adj = {i: [] for i in range(5)}
        cadj = {i: [] for i in range(5)}
        for u, v in e_set:
            adj[u].append(v)
            adj[v].append(u)
        for u, v in c_set:
            cadj[u].append(v)
            cadj[v].append(u)
        if is_connected(adj) and is_connected(cadj) and not is_bipartite(adj):
            cf = canonical_form(e_set)
            if cf not in surviving:
                degs = tuple(sorted(len(adj[i]) for i in range(5)))
                cdegs = tuple(sorted(len(cadj[i]) for i in range(5)))
                surviving[cf] = (len(e_set), degs, cdegs)

    print(f"Total isomorphism classes (connected, non-bipartite, connected complement): {len(surviving)}")
    assert len(surviving) == 5, f"Expected 5 classes, got {len(surviving)}"
    has_leaf = 0
    is_c5 = 0
    is_house = 0
    for idx, (cf, (m, degs, cdegs)) in enumerate(sorted(surviving.items(), key=lambda x: (x[1][0], x[1][1])), 1):
        print(f"  Class {idx}: |E|={m}, deg(G)={degs}, deg(G^c)={cdegs}")
        if 1 in degs:
            has_leaf += 1
        elif degs == (2, 2, 2, 2, 2):
            is_c5 += 1
            assert cdegs == (2, 2, 2, 2, 2)
        elif degs == (2, 2, 2, 3, 3):
            is_house += 1
            assert cdegs == (1, 1, 2, 2, 2)
    assert has_leaf == 3 and is_c5 == 1 and is_house == 1
    print("  [PASS] Exactly 5 classes: 1 C_5, 3 leaf-bearing graphs, 1 House (complement P_5).\n")


def verify_symbolic_identities():
    print("=== 2. Symbolic Verification of Extremal Family A*(S) & Identities ===")
    S, t, x, a, b = sp.symbols("S t x a b", real=True)

    Q = 4 * (1 - S) * t**2 + 2 * (1 - 2 * S) * t - (1 - S)

    ae, be = sp.symbols("ae be", positive=True)
    A = sp.Matrix([
        [S,  ae, 0,  0,  ae],
        [ae, 0,  be, 0,  0 ],
        [0,  be, 0,  sp.Rational(1, 2), 0],
        [0,  0,  sp.Rational(1, 2), 0,  be],
        [ae, 0,  0,  be, 0 ],
    ])
    charpoly = sp.expand(sp.det(x * sp.eye(5) - A))
    charpoly_sub = sp.expand(charpoly.subs({
        ae**2: (1 - S * (1 + 2 * t)) / 4,
        be**2: t * (t + sp.Rational(1, 2)),
    }))
    target = sp.expand((x - 1) * (x - t)**2 * (x - (S - sp.Rational(1, 2) - t)) * (x - (-sp.Rational(1, 2) - t)))
    diff = sp.factor(charpoly_sub - target)
    print(f"  charpoly(A*) - target factored = {diff}")
    rem = sp.rem(diff, Q, t)
    assert sp.simplify(rem) == 0, f"Remainder not zero: {rem}"
    print("  [PASS] charpoly(A*(S)) == (x-1)(x-t*)^2(x-(S-1/2-t*))(x-(-1/2-t*)) mod Q(t*,S)=0.")

    angle_eq = sp.factor((4 * t**3 - 3 * t) - (2 * t * (t - S) / (1 - S) - 1))
    print(f"  cos(3*phi1) - cos(2*phi0) = {angle_eq}")
    assert sp.simplify(angle_eq - (t - 1) * Q / (1 - S)) == 0
    print("  [PASS] cos(3*phi1) - cos(2*phi0) == (t - 1)*Q(t, S) / (1 - S).")

    Q_at_upper = sp.factor(Q.subs(t, (1 - S) / (2 * S)))
    print(f"  Q((1-S)/(2S), S) = {Q_at_upper}")
    assert sp.simplify(Q_at_upper - (1 - S) * (1 + S) * (1 - 2 * S) / S**2) == 0
    print("  [PASS] Q((1-S)/(2S), S) = (1-S)(1+S)(1-2S)/S^2 > 0 for all S in (0, 1/2), so a_e^2 > 0.")

    Q_at_S = sp.factor(Q.subs(t, S))
    print(f"  Q(S, S) = {Q_at_S}")
    assert sp.simplify(Q_at_S + (1 + S) * (1 - 2 * S)**2) == 0
    print("  [PASS] Q(S, S) = -(1+S)(1-2S)^2 < 0 for all S in [0, 1/2), so t*(S) > S.")

    g = (t - x) / (1 - x)
    h = -sp.Rational(1, 2) * sp.log(g)
    hp = sp.simplify(sp.diff(h, x))
    hpp = sp.simplify(sp.diff(hp, x))
    ratio = sp.simplify(hp**2 / hpp)
    target_ratio = sp.simplify((1 - g) / (2 * (1 + g)))
    assert sp.simplify(ratio - target_ratio) == 0
    print(f"  h'(x)^2 / h''(x) = {ratio} == (1 - g(x)) / (2*(1 + g(x))) [PASS]")

    lhs = sp.simplify((1 - a) / (2 * (1 + a)) + (1 - b) / (2 * (1 + b)))
    rhs = (1 - a * b) / ((1 + a) * (1 + b))
    assert sp.simplify(lhs - rhs) == 0
    print(f"  (1-a)/(2(1+a)) + (1-b)/(2(1+b)) = {lhs} < 1 - a*b on (0,1)^2 [PASS]\n")


def t_star(S):
    return (2 * S - 1 + math.sqrt(8 * S * S - 12 * S + 5)) / (4 * (1 - S))


def verify_convexity_and_simplex():
    print("=== 3. Numerical Hessian & Simplex Verification ===")
    min_eig_overall = float("inf")
    max_phi_excess = -float("inf")
    rng = np.random.default_rng(20261208)

    for S in [0.001, 0.05, 0.1, 0.2, 0.25, 0.35, 0.45, 0.49]:
        t = t_star(S)
        xs = np.linspace(0.0, S, 15)
        for x in xs:
            for y in xs:
                a = (t - x) / (1 - x)
                b = (t - y) / (1 - y)
                hp_x = (1 - t) / (2 * (t - x) * (1 - x))
                hp_y = (1 - t) / (2 * (t - y) * (1 - y))
                hpp_x = (1 - t) * (1 + t - 2 * x) / (2 * (t - x)**2 * (1 - x)**2)
                hpp_y = (1 - t) * (1 + t - 2 * y) / (2 * (t - y)**2 * (1 - y)**2)
                u = math.sqrt(a * b)
                s1 = math.sqrt(1 - u * u)
                fxx = (u / s1) * (hpp_x - hp_x * hp_x / (1 - u * u))
                fyy = (u / s1) * (hpp_y - hp_y * hp_y / (1 - u * u))
                fxy = -(u / (s1**3)) * hp_x * hp_y
                eigs = np.linalg.eigvalsh(np.array([[fxx, fxy], [fxy, fyy]]))
                min_eig_overall = min(min_eig_overall, float(eigs[0]))

        pts = rng.dirichlet(np.ones(5), size=2000) * S
        pts = np.vstack([pts, np.eye(5) * S])
        for d in pts:
            val = 0.0
            for k in range(5):
                ak = (t - d[k]) / (1 - d[k])
                ak1 = (t - d[(k + 1) % 5]) / (1 - d[(k + 1) % 5])
                val += math.acos(math.sqrt(ak * ak1))
            max_phi_excess = max(max_phi_excess, val - 2 * math.pi)

    print(f"  Min Hessian eigenvalue of f(x, y) across all grids: {min_eig_overall:.6e} (> 0)")
    print(f"  Max (Phi_t*(d) - 2*pi) across all simplex samples:  {max_phi_excess:.6e} (<= 1e-14)")
    assert min_eig_overall > 0
    assert max_phi_excess < 1e-13
    print("  [PASS] Strict joint convexity and simplex maximization confirmed.\n")


def verify_unconstrained_bfgs():
    print("=== 4. Unconstrained 15-Variable Optimization Stress Test on K_S ===")
    rng = np.random.default_rng(42)
    S_values = [0.0, 0.05, 0.15, 0.25, 0.35, 0.45]
    max_violation = -float("inf")

    for S in S_values:
        ts = t_star(S)
        best_l3 = -1.0
        for trial in range(15):
            x0 = rng.normal(0.0, 1.0, size=15)

            def neg_l3(z):
                w = np.exp(z[:5] - np.max(z[:5]))
                d = (S * w / np.sum(w)) if S > 0 else np.zeros(5)
                B = np.zeros((5, 5))
                idx = 5
                for i in range(5):
                    for j in range(i + 1, 5):
                        B[i, j] = B[j, i] = z[idx] * z[idx]
                        idx += 1
                if np.max(B) < 1e-12:
                    return 0.0
                l1_B = np.linalg.eigvalsh(B)[-1]
                B = B / l1_B
                lo, hi = 0.0, 1.0
                D = np.diag(d)
                for _ in range(38):
                    mid = 0.5 * (lo + hi)
                    if np.linalg.eigvalsh(D + mid * B)[-1] < 1.0:
                        lo = mid
                    else:
                        hi = mid
                A = D + 0.5 * (lo + hi) * B
                eigs = np.linalg.eigvalsh(A)
                return -float(eigs[2])

            res = minimize(neg_l3, x0, method="Nelder-Mead", options={"maxiter": 1500, "xatol": 1e-7, "fatol": 1e-8})
            l3 = -res.fun
            if l3 > best_l3:
                best_l3 = l3
        viol = best_l3 - ts
        max_violation = max(max_violation, viol)
        jks = (4.0 + S) / 9.0
        print(f"  S={S:4.2f}: best_l3={best_l3:.7f}, t*(S)={ts:.7f}, diff={viol:+.2e} (Jin-Ke-Sui 2026: {jks:.7f})")

    assert max_violation < 1e-6, f"Violation detected: {max_violation}"
    print(f"  [PASS] 0 violations across all S values (max diff = {max_violation:+.2e}).\n")


if __name__ == "__main__":
    verify_graph_classification()
    verify_symbolic_identities()
    verify_convexity_and_simplex()
    verify_unconstrained_bfgs()
    print("ALL VERIFICATIONS PASSED.")
