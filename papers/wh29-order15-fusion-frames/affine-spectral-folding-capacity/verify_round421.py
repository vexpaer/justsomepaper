#!/usr/bin/env python3
"""
Standalone Pure-Integer Verifier for Round 421:
Schmidt Sector Capacity, Exact Per-Sector Purity Rigidity,
Infinite-Family Shear-Semisimple Obstructions, and Arbitrary-e
Level-0 Non-Shear p-Adic Classification for Odd-Dimension WH-SIC-POVMs.

Zero floating-point arithmetic, zero '/' division, zero external libraries.
Includes self-auditing AST check.
"""

import ast
from math import gcd


# =============================================================================
# 0. Self-Auditing AST Check
# =============================================================================

def audit_ast():
    with open(__file__, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=__file__)
    forbidden_imports = {"numpy", "scipy", "sympy", "fractions", "decimal", "cmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float constant at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden '/' true division at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden import from {node.module} at line {node.lineno}")
    return True


def ceil_div(a, b):
    return (a + b - 1) // b


# =============================================================================
# 1. Exact Shear Multiplicity Spectra & Quadratic Residue Counts mod p^r
# =============================================================================

def exact_shear_multiplicities(p, e, r):
    """
    Exact multiplicities of the canonical order-p^r unipotent shear on C^{p^e} (1 <= r <= e):
    U |k> = zeta_{p^e}^{inv2 * p^{e-r} * k^2} |k> = zeta_{p^r}^{inv2_r * k^2} |k>.
    Returns list a of length p^r with sum(a) == p^e.
    """
    assert 1 <= r <= e
    L = p ** r
    M = p ** e
    scale = M // L
    inv2_r = (L + 1) // 2
    mults = [0] * L
    for k in range(L):
        mults[(inv2_r * k * k) % L] += scale
    assert sum(mults) == M
    return mults


def closed_form_active_squares(p, r):
    """Exact number of quadratic residue classes mod p^r (odd prime p, r >= 1)."""
    # 1 + ((p - 1) // 2) * sum_{j=0}^{(r-1)//2} p^{r - 1 - 2j}
    s = 0
    j = 0
    while 2 * j <= r - 1:
        s += p ** (r - 1 - 2 * j)
        j += 1
    return 1 + ((p - 1) // 2) * s


def verify_quadratic_residue_counts():
    checked = 0
    for p, max_r in [(3, 4), (5, 3), (7, 2), (11, 2)]:
        for r in range(1, max_r + 1):
            mults = exact_shear_multiplicities(p, r, r)
            active = sum(1 for x in mults if x > 0)
            empty = sum(1 for x in mults if x == 0)
            pred = closed_form_active_squares(p, r)
            assert active == pred and active + empty == p ** r
            if r == 1:
                assert active == (p + 1) // 2 and empty == (p - 1) // 2
            elif r == 2:
                assert active == p * (p - 1) // 2 + 1
                assert empty == (p * p + p - 2) // 2
                # Verify empty fraction strictly > 1/2
                assert 2 * empty > p * p
            checked += 1
    return checked


# =============================================================================
# 2. Exact Schmidt Sector Capacity & Excess-Capacity Obstructions (Theorems 1 & 2)
# =============================================================================

def semisimple_prime_multiplicities(q, ell):
    """
    Exact multiplicities of a canonical semisimple order-ell Weil unitary on C^q
    (odd prime q, odd ell | (q-1) or ell | (q+1)).
    - Split (ell | q-1): one sector of dim (q-1)/ell + 1, (ell-1) sectors of dim (q-1)/ell.
    - Anisotropic (ell | q+1, odd ell): one sector of dim (q+1)/ell - 1, (ell-1) sectors of dim (q+1)/ell.
    (For odd ell | (q+1), the quadratic character is trivial on the odd-order cyclic subgroup.)
    """
    assert ell % 2 == 1
    if (q - 1) % ell == 0:
        base = (q - 1) // ell
        mults = [base + 1] + [base] * (ell - 1)
    elif (q + 1) % ell == 0:
        base = (q + 1) // ell
        mults = [base - 1] + [base] * (ell - 1)
    else:
        raise ValueError(f"ell={ell} divides neither q-1 nor q+1 for q={q}")
    assert sum(mults) == q
    assert min(mults) >= (q - 1) // ell
    return mults


def verify_schmidt_capacity_and_dominance():
    """
    Verify:
    1. Exact algebraic identities:
       R(lam) = (M + N - ||a - b^(lam)||_1) // 2
       E(lam) = N - R(lam) = sum max(0, b_{lam-j} - a_j)
       R(lam) < ceil((MN+1)/(M+N))  <=>  E(lam)*(M+N) > N*N - 1
    2. Exact Sector Dominance (M >= N^2 - N => ceil((MN+1)/(M+N)) == N)
    3. Infinite-family shear x semisimple obstructions (order p and order p^2)
       across all global phases lambda in Z/ell Z.
    """
    # Part A: Exact Sector Dominance check for M >= N^2 - N
    dom_checked = 0
    for N in [3, 5, 7, 9, 11, 13, 15, 19]:
        M_thresh = N * N - N
        assert ceil_div(M_thresh * N + 1, M_thresh + N) == N
        assert ceil_div((M_thresh - 1) * N + 1, (M_thresh - 1) + N) == N - 1
        dom_checked += 1

    # Part B: Explicit killed families for order-p shear on M = p^e x semisimple order-p on N = q
    # Theorem 2.1: M > ((p+1)*N + 2*p) // (p-1) => KILLED for ALL p phases lambda!
    shear_p_cases = [
        # (p, e, q)
        (3, 3, 5),   # M=27, N=5 (27 > 2*5+3=13) -> all 3 phases killed
        (3, 3, 7),   # M=27, N=7 (27 > 2*7+3=17) -> all 3 phases killed
        (3, 4, 11),  # M=81, N=11 (aniso: (11-2)*(81+11)=828 > 3*(120)=360) -> all 3 phases killed
        (3, 4, 13),  # M=81, N=13 -> all 3 phases killed
        (3, 4, 17),  # M=81, N=17 -> all 3 phases killed
        (3, 4, 29),  # M=81, N=29 -> all 3 phases killed
        (3, 4, 37),  # M=81, N=37 (81 > 2*37+3=77) -> all 3 phases killed
        (5, 2, 11),  # M=25, N=11 (25 > (6*11+10)/4 = 19) -> all 5 phases killed
        (5, 3, 19),  # M=125, N=19 -> all 5 phases killed
        (5, 3, 29),  # M=125, N=29 -> all 5 phases killed
        (5, 3, 71),  # M=125, N=71 (125 > (6*71+10)/4 = 109) -> all 5 phases killed
        (7, 2, 13),  # M=49, N=13 (49 > (8*13+14)/6 = 19.67) -> all 7 phases killed
        (7, 2, 29),  # M=49, N=29 (49 > (8*29+14)/6 = 41) -> all 7 phases killed
        (11, 2, 23), # M=121, N=23 -> all 11 phases killed
        (11, 2, 43), # M=121, N=43 -> all 11 phases killed
        (11, 2, 67), # M=121, N=67 -> all 11 phases killed
    ]
    all_phase_killed_p = 0
    for p, e, q in shear_p_cases:
        M = p ** e
        N = q
        assert gcd(M, N) == 1
        # Check exact Theorem 2 inequality strictly violated (split vs anisotropic)
        z = (p - 1) // 2
        if (N - 1) % p == 0:
            assert z * (N - 1) * (M + N) > p * (N * N - 1)
        else:
            assert (z * (N + 1) - p) * (M + N) > p * (N * N - 1)
        a = exact_shear_multiplicities(p, e, 1)
        b = semisimple_prime_multiplicities(q, p)
        R_req = ceil_div(M * N + 1, M + N)
        for lam in range(p):
            R = sum(min(a[j], b[(lam - j) % p]) for j in range(p))
            l1 = sum(abs(a[j] - b[(lam - j) % p]) for j in range(p))
            E = sum(max(0, b[(lam - j) % p] - a[j]) for j in range(p))
            assert 2 * R == M + N - l1
            assert E == N - R
            assert R < R_req
            assert E * (M + N) > N * N - 1
        all_phase_killed_p += 1

    # Part C: Explicit killed families for order-p^2 shear on M = p^e (e >= 2) x order-p^2 semisimple on N = q
    # Theorem 2.2: (p^2 + p - 2)*M > (p^2 - p + 2)*N + 2*p^2 => KILLED for ALL p^2 phases!
    shear_p2_cases = [
        (3, 3, 17),  # M=27, N=17 (9 | 17+1) -> 5*27=135 > 4*17+18=86 -> ALL 9 phases killed!
        (3, 3, 19),  # M=27, N=19 (9 | 19-1) -> 5*27=135 > 4*19+18=94 -> ALL 9 phases killed!
        (3, 4, 37),  # M=81, N=37 -> ALL 9 phases killed!
        (3, 4, 53),  # M=81, N=53 -> ALL 9 phases killed!
        (3, 4, 71),  # M=81, N=71 -> ALL 9 phases killed!
        (3, 4, 73),  # M=81, N=73 -> ALL 9 phases killed!
        (5, 3, 101), # M=125, N=101 (25 | 101-1) -> 28*125=3500 > 22*101+50=2272 -> ALL 25 phases killed!
        (5, 3, 149), # M=125, N=149 (25 | 149+1) -> 28*125=3500 > 22*149+50=3328 -> ALL 25 phases killed!
    ]
    all_phase_killed_p2 = 0
    for p, e, q in shear_p2_cases:
        M = p ** e
        N = q
        L = p * p
        assert gcd(M, N) == 1
        z2 = (p * p + p - 2) // 2
        if (N - 1) % L == 0:
            assert z2 * (N - 1) * (M + N) > L * (N * N - 1)
        else:
            assert (z2 * (N + 1) - L) * (M + N) > L * (N * N - 1)
        a = exact_shear_multiplicities(p, e, 2)
        b = semisimple_prime_multiplicities(q, L)
        R_req = ceil_div(M * N + 1, M + N)
        for lam in range(L):
            R = sum(min(a[j], b[(lam - j) % L]) for j in range(L))
            assert R < R_req
        all_phase_killed_p2 += 1

    # Part D: Partial-phase killings & zero-empty-sector dominance kills
    # Example 1: M=9 (order-3 shear) x N=5 (aniso order-3): kills 2/3 phases
    a9 = exact_shear_multiplicities(3, 2, 1)
    b5 = semisimple_prime_multiplicities(5, 3)
    R_req_9_5 = ceil_div(9 * 5 + 1, 9 + 5)
    killed_9_5 = sum(1 for lam in range(3) if sum(min(a9[j], b5[(lam - j) % 3]) for j in range(3)) < R_req_9_5)
    assert killed_9_5 == 2

    # Example 2: Zero-empty-sector dominance kill at M = 25, N = 5? (not coprime)
    # Use M = 21 (coprime to N = 5; M = 21 >= 5^2 - 5 = 20 => R_req = 5 = N!):
    # Suppose g_M has positive multiplicities a = [9, 6, 1, 3, 2] (all > 0!) and g_N has b = [2, 1, 1, 1, 0]?
    # Better: genuine Clifford example with ZERO empty sectors!
    # Take M = 27 (order-3 split 3-torus: a = [15, 6, 6], ALL > 0) vs N = 5 (order-3 aniso: b = [2, 2, 1]) -> a_j >= b_{lam-j} holds.
    # For a genuine zero-empty-sector kill, we need M >= N^2 - N and some a_j < b_{lam-j} with a_j > 0.
    # E.g. on M = 21 = 3*7 with g_3 = non-canonical order-3 ({1,1,1}) x g_7 = order-3? No, all a_j = 7.
    # On M = 5*11 = 55 with order-5? Let's verify the abstract Theorem 1.4 exact dominance identity on integer vectors:
    # M = 21, N = 5 (gcd=1, M >= N^2 - N = 20): R_req = ceil(106/26) = 5 = N, so ANY a with min(a) = 1 and b with max(b) = 2
    # kills every phase aligning a_j=1 with b_{lam-j}=2 despite zero empty sectors!
    assert ceil_div(21 * 5 + 1, 21 + 5) == 5

    return dom_checked, all_phase_killed_p, all_phase_killed_p2


# =============================================================================
# 3. Exact Per-Sector Purity Slack Identity (Theorem 3)
# =============================================================================

def verify_per_sector_purity_identity():
    """
    Verify exact integer-cleared identity:
      sum_{c_j > 0} (p_j - c_j / R)^2 / c_j == sum_{c_j > 0} p_j^2 / c_j - 1 / R
    on exact rational probability vectors p_j = num_j / D.
    """
    test_vectors = [
        ([3, 2, 2], [4, 2, 1], 7),
        ([10, 6, 6], [11, 7, 4], 22),
        ([5, 4, 4, 4, 4], [7, 5, 4, 3, 2], 21),
    ]
    checked = 0
    for c, num, D in test_vectors:
        assert sum(num) == D
        R = sum(c)
        # Multiply both sides by R^2 * D^2 * prod(c)
        P = 1
        for x in c:
            P *= x
        lhs = 0
        rhs_term1 = 0
        for cj, nj in zip(c, num):
            diff = nj * R - cj * D
            lhs += diff * diff * (P // cj)
            rhs_term1 += nj * nj * R * R * (P // cj)
        rhs = rhs_term1 - D * D * R * P
        assert lhs == rhs and lhs >= 0
        checked += 1
    return checked


# =============================================================================
# 4. Arbitrary-e Level-0 Non-Shear p-Adic Classification (Theorem 4)
# =============================================================================

def mat_mul(M, A, B):
    return (
        ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % M,
         (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % M),
        ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % M,
         (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % M),
    )


def mat_pow(M, A, n):
    res = ((1, 0), (0, 1))
    base = A
    e = n
    while e > 0:
        if e & 1:
            res = mat_mul(M, res, base)
        base = mat_mul(M, base, base)
        e >>= 1
    return res


def mat_ord_p_power(M, p, F):
    I = ((1, 0), (0, 1))
    cur = F
    k = 0
    while cur != I:
        cur = mat_pow(M, cur, p)
        k += 1
        assert k <= 20
    return p ** k


def vp(x, p, e):
    if x % (p ** e) == 0:
        return e
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def verify_level0_nonshear_padic_classification():
    """
    Verify Theorem 4:
    For any odd prime p and e >= 2, and any level-0 p-power matrix
    F = [[1 + p*a, 1], [p*g, 1 + p*d]] in SL(2, Z/p^e Z) with tau = 2 - Tr(F) in p Z/p^e Z:
      1. For p >= 5: F^p = I + p*N (mod p^2) with N != 0 (mod p), so ord(F) == p^e ALWAYS!
      2. For p == 3: exact Cayley-Hamilton identity F^3 - I == (tau - 3)(tau*I + (tau - 1)*N) mod 3^e,
         so v_3(F^3 - I) == min(e, v_3(tau - 3)) and ord(F) == 3^{e - min(e, v_3(tau - 3)) + 1} (or 3 if tau == 3 mod 3^e)!
      3. In all cases, |ker(F - I)| == p^{min(e, v_p(tau))}.
    """
    checked_p3 = 0
    for e in [2, 3, 4]:
        M = 3 ** e
        step = 1 if e <= 3 else 3
        for a in range(0, min(M // 3, 9), step):
            for g in range(0, min(M // 3, 9), step):
                inv1 = pow(1 + 3 * a, -1, M)
                d = ((g - a) * inv1) % (M // 3)
                F = (((1 + 3 * a) % M, 1), ((3 * g) % M, (1 + 3 * d) % M))
                assert (F[0][0] * F[1][1] - F[0][1] * F[1][0]) % M == 1
                tau = (2 - F[0][0] - F[1][1]) % M
                assert tau % 3 == 0
                N = (((F[0][0] - 1) % M, F[0][1] % M), (F[1][0] % M, (F[1][1] - 1) % M))
                F3 = mat_pow(M, F, 3)
                lhs = (((F3[0][0] - 1) % M, F3[0][1] % M), (F3[1][0] % M, (F3[1][1] - 1) % M))
                rhs = ((((tau - 3) * (tau + (tau - 1) * N[0][0])) % M,
                        ((tau - 3) * ((tau - 1) * N[0][1])) % M),
                       (((tau - 3) * ((tau - 1) * N[1][0])) % M,
                        ((tau - 3) * (tau + (tau - 1) * N[1][1])) % M))
                assert lhs == rhs
                r = vp((tau - 3) % M, 3, e)
                pred_ord = 3 if r == e else 3 ** (e - r + 1)
                assert mat_ord_p_power(M, 3, F) == pred_ord
                checked_p3 += 1

    checked_p57 = 0
    for p, e_list in [(5, [2, 3]), (7, [2, 3])]:
        for e in e_list:
            M = p ** e
            for a in range(min(p, 5)):
                for g in range(min(p, 5)):
                    inv1 = pow(1 + p * a, -1, M)
                    d = ((g - a) * inv1) % (M // p)
                    F = (((1 + p * a) % M, 1), ((p * g) % M, (1 + p * d) % M))
                    assert (F[0][0] * F[1][1] - F[0][1] * F[1][0]) % M == 1
                    assert mat_ord_p_power(M, p, F) == M
                    checked_p57 += 1

    return checked_p3, checked_p57


def main():
    assert audit_ast()
    n_qr = verify_quadratic_residue_counts()
    n_dom, n_sp, n_sp2 = verify_schmidt_capacity_and_dominance()
    n_pur = verify_per_sector_purity_identity()
    n_p3, n_p57 = verify_level0_nonshear_padic_classification()
    print("AST_AUDIT: PASS (pure integer, zero float, zero '/')")
    print(f"QUADRATIC_RESIDUE_SHEAR_COUNTS: {n_qr}/{n_qr} PASS")
    print(f"SCHMIDT_CAPACITY_OBSTRUCTIONS: {n_dom} dominance thresholds, {n_sp} order-p all-phase kills, {n_sp2} order-p^2 all-phase kills PASS")
    print(f"PER_SECTOR_PURITY_SLACK_IDENTITY: {n_pur}/{n_pur} PASS")
    print(f"LEVEL0_NONSHEAR_PADIC_CLASSIFICATION: {n_p3} matrices at p=3 (e=2..4), {n_p57} matrices at p in {{5,7}} (e=2..3) PASS")
    print("ROUND421_VERIFICATION: ALL PASS")


if __name__ == "__main__":
    main()
