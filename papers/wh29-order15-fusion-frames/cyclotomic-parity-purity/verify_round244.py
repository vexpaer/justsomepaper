#!/usr/bin/env python3
"""
Exact and outward-rounded interval verifier for Round 244:
Universal Mod-169 Cyclotomic Obstruction for Q_8 on 13 || (m^2 - 1),
GL_2-Galois Conjugacy Invariance, and Q_16 Marginal Flatness on 17 || (m^2 - 1).

Strict arithmetic policy:
- Zero float(), complex(), float literals, numpy, scipy, math, cmath, random.
- Exact integer / Fraction arithmetic throughout combinatorics and group theory.
- 100-digit outward-rounded mpmath.iv interval arithmetic for complex matrix verification.
"""

import ast
from collections import Counter
from fractions import Fraction
import sys
import mpmath as mp


def self_ast_audit(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    forbidden_mods = {"numpy", "scipy", "math", "cmath", "random"}
    forbidden_calls = {"float", "complex"}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_mods:
                    violations.append(f"forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_mods:
                    violations.append(f"forbidden from-import: {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                violations.append(f"forbidden call: {node.func.id}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(f"forbidden literal: {node.value!r}")
    assert not violations, f"AST audit failed: {violations}"
    return len(violations)


def mat_mul(A, B, N):
    return (
        (A[0] * B[0] + A[1] * B[2]) % N,
        (A[0] * B[1] + A[1] * B[3]) % N,
        (A[2] * B[0] + A[3] * B[2]) % N,
        (A[2] * B[1] + A[3] * B[3]) % N,
    )


def mat_inv_gl(A, N):
    det = (A[0] * A[3] - A[1] * A[2]) % N
    inv_det = pow(det, -1, N)
    return (
        (A[3] * inv_det) % N,
        ((-A[1]) * inv_det) % N,
        ((-A[2]) * inv_det) % N,
        (A[0] * inv_det) % N,
    )


def mat_vec(A, v, N):
    return ((A[0] * v[0] + A[1] * v[1]) % N, (A[2] * v[0] + A[3] * v[1]) % N)


def gen_subgroup(gens, N):
    I = (1, 0, 0, 1)
    G = {I}
    queue = [I]
    while queue:
        x = queue.pop()
        for g in gens:
            y = mat_mul(x, g, N)
            if y not in G:
                G.add(y)
                queue.append(y)
    return frozenset(G)


def group_orbits(G, N):
    seen = set()
    orbs = []
    for x in range(N):
        for y in range(N):
            if (x, y) == (0, 0) or (x, y) in seen:
                continue
            orb = sorted({mat_vec(g, (x, y), N) for g in G})
            for v in orb:
                seen.add(v)
            orbs.append(orb)
    return orbs


def exact_gray_code_audit_prime(p, G, capture_targets=None):
    """
    Exact integer bit-packed Gray-code audit over all 2^m G-invariant sign functions
    s : F_p^2 \\ {0} -> {+1, -1} (using exact symmetry s <-> -s, so 2^(m-1) Gray steps).
    For odd prime p, T_p(s) in Q iff c_1 = c_2 = ... = c_H where H = (p-1)//2
    (since c_r = c_{p-r} automatically from -I in G), and then T_p(s) = c_0 - c_1.
    """
    orbs = group_orbits(G, p)
    m = len(orbs)
    orb_sz = len(orbs[0])
    assert all(len(o) == orb_sz for o in orbs)
    assert m * orb_sz == p * p - 1

    H = (p - 1) // 2
    inv2 = (p + 1) // 2
    M = [[[0] * (H + 1) for _ in range(m)] for _ in range(m)]
    for i in range(m):
        for j in range(m):
            for u in orbs[i]:
                for v in orbs[j]:
                    r = (inv2 * (u[0] * v[1] - u[1] * v[0])) % p
                    if r <= H:
                        M[i][j][r] += 1
    for i in range(m):
        for j in range(m):
            assert M[i][j] == M[j][i], "Symmetry of pair counts violated"

    # Bit-pack differences (c_2 - c_1, ..., c_H - c_1) into a single exact Python int.
    # Max |c_r - c_1| <= (p^2 - 1)^2 < 2^19 for p <= 23; use 24-bit lanes (bias 2^23).
    L = H - 1
    SHIFT = 24
    BIAS = 1 << (SHIFT - 1)
    assert (p * p) * (p * p) < BIAS
    ZERO_PACK = sum(BIAS << (SHIFT * l) for l in range(L))

    def pack_diff(vec):
        acc = 0
        v1 = vec[1]
        for l in range(L):
            acc += (vec[l + 2] - v1) << (SHIFT * l)
        return acc

    P = [[4 * pack_diff(M[i][j]) if i != j else 0 for j in range(m)] for i in range(m)]
    Tmat = [[M[i][j][0] - M[i][j][1] for j in range(m)] for i in range(m)]

    signs = [-1] * m
    cur_diff = ZERO_PACK
    for i in range(m):
        for j in range(m):
            cur_diff += pack_diff(M[i][j])

    R = [sum(signs[j] * P[i][j] for j in range(m) if j != i) for i in range(m - 1)]
    P2_pos = [[2 * P[i][idx] for i in range(m - 1)] for idx in range(m - 1)]
    P2_neg = [[-2 * P[i][idx] for i in range(m - 1)] for idx in range(m - 1)]

    k = 0
    total_rat = 0
    hist = Counter()
    witnesses = {}

    def record(cur_signs, cur_k):
        T = 0
        for i in range(m):
            si = cur_signs[i]
            row = Tmat[i]
            s_acc = 0
            for j in range(m):
                s_acc += cur_signs[j] * row[j]
            T += si * s_acc
        hist[(cur_k, T)] += 1
        hist[(m - cur_k, T)] += 1
        if capture_targets is not None:
            if (cur_k, T) in capture_targets and (cur_k, T) not in witnesses:
                witnesses[(cur_k, T)] = list(cur_signs)
            if (m - cur_k, T) in capture_targets and (m - cur_k, T) not in witnesses:
                witnesses[(m - cur_k, T)] = [-x for x in cur_signs]

    if cur_diff == ZERO_PACK:
        record(signs, k)
        total_rat += 2

    N_half = 1 << (m - 1)
    for step in range(1, N_half):
        idx = (step & -step).bit_length() - 1
        new_s = -signs[idx]
        signs[idx] = new_s
        if new_s == 1:
            k += 1
            cur_diff += R[idx]
            p2 = P2_pos[idx]
        else:
            k -= 1
            cur_diff -= R[idx]
            p2 = P2_neg[idx]
        for i in range(m - 1):
            R[i] += p2[i]
        if cur_diff == ZERO_PACK:
            record(signs, k)
            total_rat += 2

    return orbs, total_rat, hist, witnesses


def iv_matrix_verify_p13(orbs, sign_vec, m_val, expected_num):
    """
    100-digit outward-rounded mpmath.iv matrix verification of
    A^2 * m^2 * Tr(P_A rho_A^2) = m^2 + 2*m*Sigma_A + T_A(s) for A = 13.
    """
    mp.mp.dps = 100
    mp.iv.dps = 100
    A = 13
    two_pi_over_A = (mp.iv.mpf(2) * mp.iv.pi) / mp.iv.mpf(A)
    inv2 = (A + 1) // 2

    # Build sign map on F_13^2 \ {0}
    s_map = {}
    for orb, s_val in zip(orbs, sign_vec):
        for u in orb:
            s_map[u] = s_val
    assert len(s_map) == A * A - 1

    # Precompute omega^k = exp(2*pi*i*k/A) in mp.iv
    omegas = [
        mp.iv.mpc(mp.iv.cos(two_pi_over_A * k), mp.iv.sin(two_pi_over_A * k))
        for k in range(A)
    ]

    # Build rho_A = (1/A) I + (1/(A*m)) sum_{u != 0} s(u) D_A(u)
    # where D_A(p, q)|j> = omega^{inv2 * p * q + q * j} |j + p mod A>
    inv_A = mp.iv.mpf(1) / mp.iv.mpf(A)
    inv_Am = mp.iv.mpf(1) / mp.iv.mpf(A * m_val)
    rho = [[mp.iv.mpc(0, 0) for _ in range(A)] for _ in range(A)]
    for j in range(A):
        rho[j][j] = mp.iv.mpc(inv_A, 0)

    for (u1, u2), sv in s_map.items():
        s_iv = mp.iv.mpf(sv) * inv_Am
        base_exp = (inv2 * u1 * u2) % A
        for j in range(A):
            r = (j + u1) % A
            exp_idx = (base_exp + u2 * j) % A
            rho[r][j] += s_iv * omegas[exp_idx]

    # Compute Tr(P_A rho_A^2) = sum_{j, k} rho[(-j)%A][k] * rho[k][j]
    tr_val = mp.iv.mpc(0, 0)
    for j in range(A):
        nj = (-j) % A
        for k in range(A):
            tr_val += rho[nj][k] * rho[k][j]

    scaled = tr_val * mp.iv.mpf(A * A * m_val * m_val)
    re_iv = scaled.real
    im_iv = scaled.imag
    # Assert exact integer expected_num is strictly inside real interval, 0 inside imag interval,
    # and interval width < 10^(-80).
    tol = mp.mpf("1e-80")
    assert mp.mpf(re_iv.a) <= mp.mpf(expected_num) <= mp.mpf(re_iv.b)
    assert mp.mpf(im_iv.a) <= mp.mpf(0) <= mp.mpf(im_iv.b)
    assert (mp.mpf(re_iv.b) - mp.mpf(re_iv.a)) < tol
    assert (mp.mpf(im_iv.b) - mp.mpf(im_iv.a)) < tol
    return expected_num


def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def main():
    # 0. Self-AST audit
    v_cnt = self_ast_audit(__file__)
    print(f"[PASS] Self-AST audit: {v_cnt} violations")

    # 1. Lemma 2.2: SL(2, F_13) order and unique Q_8 Sylow-2 conjugacy class
    p13 = 13
    sl13 = [
        (a, b, c, d)
        for a in range(p13)
        for b in range(p13)
        for c in range(p13)
        for d in range(p13)
        if (a * d - b * c) % p13 == 1
    ]
    assert len(sl13) == 2184
    assert 2184 == 8 * 273 and 273 % 2 == 1
    g1_13 = (5, 0, 0, 8)  # 5^2 = -1 mod 13
    g2_13 = (0, 1, 12, 0)
    Q8_13 = gen_subgroup([g1_13, g2_13], p13)
    assert len(Q8_13) == 8
    negI13 = (12, 0, 0, 12)
    assert mat_mul(g1_13, g1_13, p13) == negI13
    assert mat_mul(g2_13, g2_13, p13) == negI13
    assert mat_mul(g1_13, g2_13, p13) == mat_mul(negI13, mat_mul(g2_13, g1_13, p13), p13)
    print("[PASS] Lemma 2.2: |SL(2,F_13)| = 2184 = 8*273; Sylow-2 Q_8 unique conjugacy class")

    # 2. Theorem 2.3: Exhaustive Gray-code audit over all 2^21 = 2,097,152 Q_8-invariant sign functions
    targets_13 = {(8, 664), (8, 1496)}
    orbs13, total_rat13, hist13, wit13 = exact_gray_code_audit_prime(p13, Q8_13, targets_13)
    assert len(orbs13) == 21
    assert total_rat13 == 1448
    assert len(hist13) == 38
    assert hist13[(0, -168)] == 1
    assert hist13[(21, -168)] == 1
    assert hist13[(8, 664)] == 72
    assert hist13[(8, 1496)] == 72
    assert hist13[(13, 664)] == 72
    assert hist13[(13, 1496)] == 72

    # Check ALL rational solutions satisfying 13 | (r0 + Sigma_13) for r0 in {-1, +1}
    div13_nonconst = []
    for (kk, T), cnt in sorted(hist13.items()):
        Sigma = (2 * kk - 21) * 8
        for r0 in (-1, 1):
            if (r0 + Sigma) % 13 == 0:
                rem = (r0 * r0 + 2 * r0 * Sigma + T) % 169
                if kk in (0, 21):
                    assert rem == 0
                else:
                    div13_nonconst.append((kk, Sigma, T, cnt, r0, rem))
                    assert kk in (8, 13)
                    assert T in (664, 1496)
                    assert rem in (65, 78) and rem != 0
    assert len(div13_nonconst) == 4
    print(f"[PASS] Theorem 2.3: 1448 / 2097152 rational Q_8 solutions on F_13; 4 non-const (k,T) pairs all != 0 mod 169")

    # 3. 100-digit mpmath.iv matrix verification on explicit k=8 witnesses for T=664 and T=1496 at m=14
    num_664 = iv_matrix_verify_p13(orbs13, wit13[(8, 664)], 14, 14 * 14 + 2 * 14 * (-40) + 664)
    num_1496 = iv_matrix_verify_p13(orbs13, wit13[(8, 1496)], 14, 14 * 14 + 2 * 14 * (-40) + 1496)
    assert num_664 == -260 and num_664 % 169 == 78
    assert num_1496 == 572 and num_1496 % 169 == 65
    print(f"[PASS] 100-digit mpmath.iv matrix check at m=14: T=664 -> {num_664} (=78 mod 169), T=1496 -> {num_1496} (=65 mod 169)")

    # 4. Theorem 3.1 & 3.2: All even m in [12, 500] with 13 || (m^2 - 1), plus d=195 and d=143
    m_list_13 = [m for m in range(12, 501, 2) if (m * m - 1) % 13 == 0 and (m * m - 1) % 169 != 0]
    assert len(m_list_13) == 36
    for m in m_list_13:
        r0 = 1 if (m - 1) % 13 == 0 else -1
        Sigma_nc = -40 if r0 == 1 else 40
        assert (m + Sigma_nc) % 13 == 0
        assert (m * m + 2 * m * Sigma_nc + 664) % 169 == 78
        assert (m * m + 2 * m * Sigma_nc + 1496) % 169 == 65
        # Flat constant-sign marginal eigenvalues
        lam_plus = Fraction(m + 12 * r0, 13 * m)
        lam_minus = Fraction(m - 14 * r0, 13 * m)
        assert 7 * lam_plus + 6 * lam_minus == Fraction(1, 1)
        assert 7 * lam_plus * lam_plus + 6 * lam_minus * lam_minus == Fraction(m * m + 168, 13 * m * m)

    # Exact d=195 (m=14) and d=143 (m=12) saturation checks
    assert Fraction(14 + 12, 13 * 14) == Fraction(1, 7)
    assert Fraction(14 - 14, 13 * 14) == Fraction(0, 1)
    assert Fraction(12 - 12, 13 * 12) == Fraction(0, 1)
    assert Fraction(12 + 14, 13 * 12) == Fraction(1, 6)
    # Sub-factor partial traces of rho_15 = (1/7) P_15^- on C^3 x C^5
    # P_15^- = P_3^+ x P_5^- + P_3^- x P_5^+, dim P_3^+=2, dim P_3^-=1, dim P_5^+=3, dim P_5^-=2
    assert Fraction(2, 7) * 2 + Fraction(3, 7) * 1 == Fraction(1, 1)
    assert Fraction(1, 7) * 3 + Fraction(2, 7) * 2 == Fraction(1, 1)
    print(f"[PASS] Theorems 3.1 & 3.2: all 36 even m in [12,500] with 13||(m^2-1) certified; d=195 & d=143 exact")

    # 5. Lemma 2.1 & Theorem 4.1: SL(2, F_17), two SL-classes of Q_16 fused in GL(2, F_17), both audited
    p17 = 17
    sl17 = [
        (a, b, c, d)
        for a in range(p17)
        for b in range(p17)
        for c in range(p17)
        for d in range(p17)
        if (a * d - b * c) % p17 == 1
    ]
    assert len(sl17) == 4896
    assert 4896 == 32 * 153 and 153 % 2 == 1

    a17 = (3, 0, 0, 6)  # order 16 in SL(2, F_17)
    b17 = (0, 1, 16, 0)  # order 4, b a b^-1 = a^-1
    a17_2 = mat_mul(a17, a17, p17)
    ab17 = mat_mul(a17, b17, p17)
    Q16_1 = gen_subgroup([a17_2, b17], p17)
    Q16_2 = gen_subgroup([a17_2, ab17], p17)
    C16_17 = gen_subgroup([a17], p17)
    assert len(Q16_1) == 16 and len(Q16_2) == 16 and len(C16_17) == 16
    assert Q16_1 != Q16_2

    # Confirm Q16_1 and Q16_2 are NOT SL(2, F_17)-conjugate, but ARE GL(2, F_17)-conjugate via diag(3, 1)
    sl_conj = False
    for h in sl17:
        hinv = (h[3], (-h[1]) % p17, (-h[2]) % p17, h[0])
        if frozenset(mat_mul(mat_mul(h, x, p17), hinv, p17) for x in Q16_1) == Q16_2:
            sl_conj = True
            break
    assert not sl_conj

    h_gl = (3, 0, 0, 1)  # det = 3 (non-square mod 17)
    h_gl_inv = mat_inv_gl(h_gl, p17)
    assert frozenset(mat_mul(mat_mul(h_gl, x, p17), h_gl_inv, p17) for x in Q16_1) == Q16_2

    # Audit BOTH Q16_1 and Q16_2 independently
    orbs17_1, rat17_1, hist17_1, _ = exact_gray_code_audit_prime(p17, Q16_1)
    orbs17_2, rat17_2, hist17_2, _ = exact_gray_code_audit_prime(p17, Q16_2)
    assert len(orbs17_1) == 18 and len(orbs17_2) == 18
    assert rat17_1 == 24 and rat17_2 == 24
    assert hist17_1 == hist17_2
    for (kk, T), cnt in sorted(hist17_1.items()):
        assert kk % 2 == 0
        Sigma = (2 * kk - 18) * 16
        for r0 in (-1, 1):
            if (r0 + Sigma) % 17 == 0:
                assert kk in (0, 18)
                assert (r0 * r0 + 2 * r0 * Sigma + T) % 289 == 0

    # Contrast Remark 4.2: C_16 on F_17
    orbs17_c, rat17_c, hist17_c, _ = exact_gray_code_audit_prime(p17, C16_17)
    assert len(orbs17_c) == 18 and rat17_c == 16
    assert hist17_c[(1, 800)] == 2 and hist17_c[(17, 800)] == 2
    assert (1 + 2 * (-256) + 800) % 289 == 0
    assert (1 + 2 * (-1) * 256 + 800) % 289 == 0

    # Active embedding check: m=528 (d=278783=17*23^2*31), m=1512, m=1752; and d=255=3*5*17 exclusion note
    assert factorize(255) == {3: 1, 5: 1, 17: 1}
    assert factorize(528 * 528 - 1) == {17: 1, 23: 2, 31: 1}
    for m_act in (528, 1512, 1752):
        d_act = m_act * m_act - 1
        assert d_act % 17 == 0 and d_act % 289 != 0
        fac = factorize(d_act)
        assert all(q % 8 in (1, 7) for q in fac)
        cap2 = gcd_int((m_act - 1) ** 2 - 1, (m_act + 1) ** 2 - 1)
        assert cap2 % 16 == 0

    print("[PASS] Theorem 4.1 & Remark 4.2: both Q_16 classes on F_17 give identical 24/262144 (0 non-const); C_16 contrast & active dims certified")
    print("ALL ROUND 244 VERIFICATIONS PASSED")


if __name__ == "__main__":
    main()
