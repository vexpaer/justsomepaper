#!/usr/bin/env python3
"""
Exact rational (Fraction) verification of the conceptual, case-free proof of
MathOverflow 38992 (Jeff's Coxeter-number identity on extended Dynkin diagrams)
across all classical families A_r (r<=7), B_r (2<=r<=8), C_r (2<=r<=8),
D_r (4<=r<=8), and all five exceptional root systems G2, F4, E6, E7, E8.
"""

from fractions import Fraction
from collections import deque

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))

def vec_add(u, v):
    return tuple(a + b for a, b in zip(u, v))

def vec_sub(u, v):
    return tuple(a - b for a, b in zip(u, v))

def vec_scale(c, u):
    return tuple(c * a for a in u)

def coroot(v):
    n2 = dot(v, v)
    return tuple(Fraction(2) * a / n2 for a in v)

def cartan_entry(a, b):
    # <a, b^v> = 2(a,b)/(b,b)
    return Fraction(2) * dot(a, b) / dot(b, b)

def solve_linear_system(A, b):
    # Exact Gaussian elimination over Fraction
    n = len(b)
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix"
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1) / M[col][col]
        for j in range(col, n + 1):
            M[col][j] *= inv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]

def generate_positive_roots(simple_roots):
    # BFS generation of positive roots from simple roots using Cartan strings
    r = len(simple_roots)
    if r == 0:
        return []
    pos = set(simple_roots)
    q = deque(simple_roots)
    while q:
        beta = q.popleft()
        for a in simple_roots:
            # Check if beta + a is a root via reflection string
            # Actually, standard root string: compute p = max {k>=0 : beta - k*a in pos or beta - k*a == 0}
            # Wait: for beta != a, beta - k*a is positive iff it's in pos
            if beta == a:
                continue
            p = 0
            cur = beta
            while True:
                nxt = vec_sub(cur, a)
                if nxt in pos:
                    p += 1
                    cur = nxt
                else:
                    break
            c = cartan_entry(beta, a) # p - q = <beta, a^v>
            q_val = p - c
            if q_val > 0:
                nxt = vec_add(beta, a)
                if nxt not in pos:
                    pos.add(nxt)
                    q.append(nxt)
    return list(pos)

def connected_components(nodes, adj):
    visited = set()
    comps = []
    for v in nodes:
        if v not in visited:
            comp = []
            q = deque([v])
            visited.add(v)
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if w not in visited:
                        visited.add(w)
                        q.append(w)
            comps.append(sorted(comp))
    return comps

def root_system_A(r):
    # Ambient R^{r+1}
    simples = []
    for i in range(r):
        v = [Fraction(0)] * (r + 1)
        v[i] = Fraction(1)
        v[i + 1] = Fraction(-1)
        simples.append(tuple(v))
    n = [1] * (r + 1)
    theta = tuple(sum(simples[i][d] for i in range(r)) for d in range(r + 1))
    return f"A_{r}", simples, theta, n

def root_system_B(r):
    simples = []
    for i in range(r - 1):
        v = [Fraction(0)] * r
        v[i] = Fraction(1)
        v[i + 1] = Fraction(-1)
        simples.append(tuple(v))
    v = [Fraction(0)] * r
    v[r - 1] = Fraction(1)
    simples.append(tuple(v))
    # theta = a1 + 2a2 + ... + 2ar = e1 + e2
    n = [1, 1] + [2] * (r - 1)
    theta = [Fraction(0)] * r
    theta[0] = Fraction(1); theta[1] = Fraction(1)
    return f"B_{r}", simples, tuple(theta), n

def root_system_C(r):
    simples = []
    for i in range(r - 1):
        v = [Fraction(0)] * r
        v[i] = Fraction(1)
        v[i + 1] = Fraction(-1)
        simples.append(tuple(v))
    v = [Fraction(0)] * r
    v[r - 1] = Fraction(2)
    simples.append(tuple(v))
    # theta = 2a1 + ... + 2a_{r-1} + ar = 2 e1
    n = [1] + [2] * (r - 1) + [1]
    theta = [Fraction(0)] * r
    theta[0] = Fraction(2)
    return f"C_{r}", simples, tuple(theta), n

def root_system_D(r):
    simples = []
    for i in range(r - 1):
        v = [Fraction(0)] * r
        v[i] = Fraction(1)
        v[i + 1] = Fraction(-1)
        simples.append(tuple(v))
    v = [Fraction(0)] * r
    v[r - 2] = Fraction(1)
    v[r - 1] = Fraction(1)
    simples.append(tuple(v))
    # theta = a1 + 2a2 + ... + 2a_{r-2} + a_{r-1} + ar = e1 + e2
    n = [1, 1] + [2] * (r - 3) + [1, 1]
    theta = [Fraction(0)] * r
    theta[0] = Fraction(1); theta[1] = Fraction(1)
    return f"D_{r}", simples, tuple(theta), n

def root_system_G2():
    a1 = (Fraction(1), Fraction(-1), Fraction(0))
    a2 = (Fraction(-2), Fraction(1), Fraction(1))
    theta = vec_add(vec_scale(Fraction(3), a1), vec_scale(Fraction(2), a2))
    return "G_2", [a1, a2], theta, [1, 3, 2]

def root_system_F4():
    a1 = (Fraction(0), Fraction(1), Fraction(-1), Fraction(0))
    a2 = (Fraction(0), Fraction(0), Fraction(1), Fraction(-1))
    a3 = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    a4 = (Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2))
    theta = (Fraction(1), Fraction(1), Fraction(0), Fraction(0))
    return "F_4", [a1, a2, a3, a4], theta, [1, 2, 3, 4, 2]

def root_system_E8():
    a1 = (Fraction(1,2), Fraction(-1,2), Fraction(-1,2), Fraction(-1,2),
          Fraction(-1,2), Fraction(-1,2), Fraction(-1,2), Fraction(1,2))
    a2 = (Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    a3 = (Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    a4 = (Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    a5 = (Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    a6 = (Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    a7 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0))
    a8 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0))
    theta = (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(1))
    return "E_8", [a1, a2, a3, a4, a5, a6, a7, a8], theta, [1, 2, 3, 4, 6, 5, 4, 3, 2]

def root_system_E7():
    # E7 inside E8: first 7 simple roots of E8; highest root is (0,0,0,0,0,-1,1,0)? No, in E7 theta = (0,0,0,0,0,0, -1/2... wait: e6+e7? No, e8-e7? Let's compute!)
    _, simples8, _, _ = root_system_E8()
    simples = simples8[:7]
    # theta for E7: 2a1 + 2a2 + 3a3 + 4a4 + 3a5 + 2a6 + a7
    n_coefs = [2, 2, 3, 4, 3, 2, 1]
    theta = tuple(sum(Fraction(n_coefs[i]) * simples[i][d] for i in range(7)) for d in range(8))
    return "E_7", simples, theta, [1] + n_coefs

def root_system_E6():
    _, simples8, _, _ = root_system_E8()
    simples = simples8[:6]
    n_coefs = [1, 2, 2, 3, 2, 1]
    theta = tuple(sum(Fraction(n_coefs[i]) * simples[i][d] for i in range(6)) for d in range(8))
    return "E_6", simples, theta, [1] + n_coefs

def verify_system(name, simples, theta, n):
    r = len(simples)
    a0 = vec_scale(Fraction(-1), theta)
    alphas = [a0] + simples
    theta_norm2 = dot(theta, theta)
    # Check theta = sum_{k=1}^r n_k alpha_k
    chk_theta = tuple(sum(Fraction(n[k]) * alphas[k][d] for k in range(1, r + 1)) for d in range(len(theta)))
    assert chk_theta == theta, f"{name}: theta mismatch"

    # Extended Cartan matrix C_hat[i][j] = <alpha_i, alpha_j^v>
    C_hat = [[cartan_entry(alphas[i], alphas[j]) for j in range(r + 1)] for i in range(r + 1)]
    # Check C_hat * n = 0
    for i in range(r + 1):
        assert sum(C_hat[j][i] * n[j] for j in range(r + 1)) == 0, f"{name}: C_hat n != 0 at {i}"

    # Comarks n^v
    nv = [Fraction(n[j]) * dot(alphas[j], alphas[j]) / theta_norm2 for j in range(r + 1)]
    assert all(x.denominator == 1 for x in nv), f"{name}: non-integer comarks {nv}"
    nv = [int(x) for x in nv]
    # Check C_hat^T * nv = 0
    for j in range(r + 1):
        assert sum(C_hat[j][i] * nv[i] for i in range(r + 1)) == 0, f"{name}: C_hat^T nv != 0 at {j}"

    # Coxeter number of D:
    pos_D = generate_positive_roots(simples)
    h_D = 2 * len(pos_D) // r
    assert h_D == sum(n), f"{name}: h(D)={h_D} != sum(n)={sum(n)}"

    # For each k in 1..r:
    for k in range(1, r + 1):
        rem = [j for j in range(r + 1) if j != k]
        adj = {j: [] for j in rem}
        for u in rem:
            for v in rem:
                if u != v and C_hat[u][v] != 0:
                    adj[u].append(v)
        comps = connected_components(rem, adj)

        # Verify pairwise orthogonality of components
        for i1 in range(len(comps)):
            for i2 in range(i1 + 1, len(comps)):
                for u in comps[i1]:
                    for v in comps[i2]:
                        assert dot(alphas[u], alphas[v]) == 0

        is_long = (dot(alphas[k], alphas[k]) == theta_norm2)
        total_lhs = Fraction(0)
        total_proj_ratio = Fraction(0)

        for comp in comps:
            comp_alphas = [alphas[j] for j in comp]
            pos_i = generate_positive_roots(comp_alphas)
            r_i = len(comp)
            assert (2 * len(pos_i)) % r_i == 0
            h_i = (2 * len(pos_i)) // r_i

            # Verify Schur's Lemma quadratic form identity on simple roots of comp:
            # sum_{b in pos_i} (b, x)^2 / (b, b) == (h_i / 2) * (x, x)
            for x in comp_alphas:
                q_val = sum(dot(b, x)**2 / dot(b, b) for b in pos_i)
                assert q_val == Fraction(h_i, 2) * dot(x, x), f"{name} k={k}: Schur failed"

            # Projection pi_i(-alpha_k) = sum_{j in comp} (n_j / n_k) alpha_j
            pi_ak = tuple(sum(Fraction(n[j], n[k]) * alphas[j][d] for j in comp) for d in range(len(theta)))
            proj_ratio = dot(pi_ak, pi_ak) / dot(alphas[k], alphas[k])
            total_proj_ratio += proj_ratio

            if n[k] > 1:
                if is_long:
                    # Check {0,1}-pairing: <beta, -alpha_k^v> in {0, 1} for all beta in pos_i
                    neg_ak = vec_scale(Fraction(-1), alphas[k])
                    for b in pos_i:
                        p = cartan_entry(b, neg_ak)
                        assert p in (Fraction(0), Fraction(1)), f"{name} k={k} long: pairing {p}"
                    # Check componentwise identity: (1/(n_k * h_i)) * sum_{j in comp} n_j == proj_ratio
                    comp_lhs = Fraction(sum(n[j] for j in comp), n[k] * h_i)
                    assert comp_lhs == proj_ratio, f"{name} k={k} long: comp_lhs {comp_lhs} != {proj_ratio}"
                    total_lhs += comp_lhs
                else:
                    # Short case: <-alpha_k, beta^v> in {0, 1} for all beta in pos_i
                    neg_ak = vec_scale(Fraction(-1), alphas[k])
                    for b in pos_i:
                        p = cartan_entry(neg_ak, b)
                        assert p in (Fraction(0), Fraction(1)), f"{name} k={k} short: pairing {p}"
                    comp_lhs = Fraction(sum(nv[j] for j in comp), nv[k] * h_i)
                    assert comp_lhs == proj_ratio, f"{name} k={k} short: comp_lhs {comp_lhs} != {proj_ratio}"
                    total_lhs += comp_lhs
            else:
                # n_k == 1
                assert len(comps) == 1
                assert h_i == h_D
                comp_lhs = Fraction(sum(n[j] for j in comp), n[k] * h_i)
                assert comp_lhs == Fraction(h_D - 1, h_D)

        if n[k] > 1:
            assert total_proj_ratio == Fraction(1)
            assert total_lhs == Fraction(1), f"{name} k={k}: total_lhs {total_lhs} != 1"

    return r

def main():
    systems = (
        [root_system_A(r) for r in range(1, 8)] +
        [root_system_B(r) for r in range(2, 9)] +
        [root_system_C(r) for r in range(2, 9)] +
        [root_system_D(r) for r in range(4, 9)] +
        [root_system_G2(), root_system_F4(), root_system_E6(), root_system_E7(), root_system_E8()]
    )
    for name, simples, theta, n in systems:
        verify_system(name, simples, theta, n)
        print(f"PASS: {name}")

    # Verify Jeff's Example 5a typo note on G2 (k=2, long, n_2=2)
    _, _, _, n_g2 = root_system_G2()
    assert n_g2 == [1, 3, 2]
    assert Fraction(n_g2[0], 2) + Fraction(n_g2[1], 2) == Fraction(n_g2[2])
    print("PASS: G2 Example 5a typo verified (n_1=3, not 1; (1+3)/2 = 2 = n_2)")
    print("ALL_PASS")

if __name__ == "__main__":
    main()
