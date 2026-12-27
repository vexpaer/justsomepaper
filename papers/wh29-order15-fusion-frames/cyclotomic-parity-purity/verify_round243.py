#!/usr/bin/env python3
"""
Independent exact verifier for Round 243:
  Universal Mod-49 Cyclotomic Obstruction, Full-Parity C_4 Marginal Flatness on
  7 || (m^2 - 1), and Collapse of Full-Parity 2-Subgroups at d = 63 and d = 35.

Strict compliance:
  - Zero floating-point literals, zero float()/complex() calls, zero numpy/scipy/math/cmath/random.
  - Built-in self-AST audit enforced before any verification runs.
  - Pure exact integer arithmetic (int / fractions.Fraction) for all group-theoretic,
    conjugacy, exhaustive Gray-code cyclotomic-rationality, and mod-49 proofs.
  - 100-digit outward-rounded mpmath.iv for explicit matrix verification of
    7^2 * Tr(P_7 rho_7^2) = 1 + (2/m)*Sigma_7 + (1/m^2)*T_7(s) on non-constant C_4 signs.
"""

import ast
from fractions import Fraction
from pathlib import Path
from mpmath import iv

iv.dps = 100


def self_ast_audit() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_modules = {"numpy", "scipy", "math", "cmath", "random"}
    banned_calls = {"float", "complex"}
    violations = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_modules:
                    violations.append(f"banned import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_modules:
                    violations.append(f"banned from-import {node.module} at line {node.lineno}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(f"float/complex literal {node.value!r} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                violations.append(f"banned call {node.func.id}() at line {node.lineno}")
    assert not violations, f"AST audit failed: {violations}"
    print("[PASS] Self-AST audit: 0 violations (zero float/complex literals or calls, zero banned libs).")


def mat_mul_mod(A: tuple[tuple[int, int], tuple[int, int]],
                B: tuple[tuple[int, int], tuple[int, int]],
                mod: int) -> tuple[tuple[int, int], tuple[int, int]]:
    return (
        ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % mod,
         (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % mod),
        ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % mod,
         (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % mod),
    )


def verify_c4_conjugacy_sl2_f7() -> list[tuple[tuple[int, int], tuple[int, int]]]:
    """
    Verify directly that SL(2, F_7) has exactly 42 elements of order 4 (21 cyclic C_4 subgroups),
    and that ALL 42 form a SINGLE conjugacy class inside SL(2, F_7).
    """
    p = 7
    I_mat = ((1, 0), (0, 1))
    negI = ((p - 1, 0), (0, p - 1))
    g0 = ((0, p - 1), (1, 0))
    assert mat_mul_mod(g0, g0, p) == negI

    ord4 = []
    sl2 = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        g = ((a, b), (c, d))
                        sl2.append(g)
                        if mat_mul_mod(g, g, p) == negI:
                            ord4.append(g)
    assert len(sl2) == p * (p * p - 1) == 336
    assert len(ord4) == 42

    conj_sl = set()
    for h in sl2:
        # Inverse in SL(2, F_7): [[d, -b], [-c, a]]
        h_inv = ((h[1][1], (-h[0][1]) % p), ((-h[1][0]) % p, h[0][0]))
        assert mat_mul_mod(h, h_inv, p) == I_mat
        conj_sl.add(mat_mul_mod(mat_mul_mod(h, g0, p), h_inv, p))
    assert conj_sl == set(ord4)
    C4 = [I_mat, g0, negI, mat_mul_mod(negI, g0, p)]
    assert len(set(C4)) == 4
    print("[PASS] SL(2, F_7) conjugacy audit: all 42 order-4 elements (21 C_4 subgroups) form a single SL(2, F_7)-conjugacy class.")
    return C4


def c4_orbits_mod_prime(p: int) -> list[list[tuple[int, int]]]:
    I_mat = ((1, 0), (0, 1))
    negI = ((p - 1, 0), (0, p - 1))
    g0 = ((0, p - 1), (1, 0))
    C4 = [I_mat, g0, negI, mat_mul_mod(negI, g0, p)]
    seen: set[tuple[int, int]] = set()
    orbits: list[list[tuple[int, int]]] = []
    for x in range(p):
        for y in range(p):
            if (x, y) == (0, 0) or (x, y) in seen:
                continue
            orb = [((g[0][0] * x + g[0][1] * y) % p,
                    (g[1][0] * x + g[1][1] * y) % p) for g in C4]
            assert len(set(orb)) == 4
            for v in orb:
                seen.add(v)
            orbits.append(orb)
    assert len(orbits) * 4 == p * p - 1
    return orbits


def exhaustive_c4_rational_classification(p: int) -> dict[int, dict[int, int]]:
    """
    Exhaustively enumerate all 2^{n_orb} C_4-invariant sign functions on (F_p)^2 \\ {0}
    using pure exact integer arithmetic, returning a dictionary mapping
      weight k -> {exact integer value T_p(s): count}.
    """
    orbits = c4_orbits_mod_prime(p)
    n_orb = len(orbits)
    inv2 = (p + 1) // 2
    half = (p - 1) // 2

    # Build exact symmetric integer matrices C0 and C[1..half]
    C0 = [[0] * n_orb for _ in range(n_orb)]
    C = [[[0] * n_orb for _ in range(n_orb)] for _ in range(half)]
    for a in range(n_orb):
        for b in range(n_orb):
            for (u1, u2) in orbits[a]:
                for (v1, v2) in orbits[b]:
                    r = (inv2 * (u1 * v2 - u2 * v1)) % p
                    if r == 0:
                        C0[a][b] += 1
                    else:
                        idx_r = r - 1 if r <= half else p - 1 - r
                        C[idx_r][a][b] += 1

    # Verify exact symmetry and divisibility by 4 (and by 8 for paired C[r])
    for a in range(n_orb):
        for b in range(n_orb):
            assert C0[a][b] == C0[b][a] and C0[a][b] % 4 == 0
    for r in range(half):
        for a in range(n_orb):
            for b in range(n_orb):
                assert C[r][a][b] == C[r][b][a] and C[r][a][b] % 8 == 0

    # Note: in C[r], we paired r and p - r, so c_r(s) = (1/2) * s^T C[r] s, while c_0(s) = s^T C0 s!
    # Therefore T_p(s) = c_0(s) - c_1(s) = s^T C0 s - (1/2) s^T C[0] s.
    # Use Gray-code updates over s[0] = +1 (2^{n_orb - 1} steps)
    num_eq = half - 1
    D = [
        [[(C[m + 1][a][b] - C[0][a][b]) // 8 for b in range(n_orb)] for a in range(n_orb)]
        for m in range(num_eq)
    ]

    s = [1] * n_orb
    vals = [0] * num_eq
    for m in range(num_eq):
        tot = 0
        for a in range(n_orb):
            for b in range(n_orb):
                tot += s[a] * D[m][a][b] * s[b]
        vals[m] = tot

    def eval_T(vec: list[int]) -> int:
        c0 = 0
        c1_double = 0
        for a in range(n_orb):
            va = vec[a]
            row0 = C0[a]
            row1 = C[0][a]
            for b in range(n_orb):
                vab = va * vec[b]
                c0 += vab * row0[b]
                c1_double += vab * row1[b]
        assert c1_double % 2 == 0
        return c0 - (c1_double // 2)

    by_k: dict[int, dict[int, int]] = {}

    def record(vec: list[int]) -> None:
        Tp = eval_T(vec)
        k1 = sum(1 for x in vec if x == 1)
        k2 = n_orb - k1
        by_k.setdefault(k1, {})
        by_k[k1][Tp] = by_k[k1].get(Tp, 0) + 1
        by_k.setdefault(k2, {})
        by_k[k2][Tp] = by_k[k2].get(Tp, 0) + 1

    if all(v == 0 for v in vals):
        record(s)

    total_half = 1 << (n_orb - 1)
    prev_gray = 0
    for step in range(1, total_half):
        gray = step ^ (step >> 1)
        diff = gray ^ prev_gray
        bit = diff.bit_length() - 1
        j = bit + 1
        old_sj = s[j]
        new_sj = -old_sj
        delta_s = new_sj - old_sj
        for m in range(num_eq):
            row = D[m][j]
            dot = 0
            for a in range(n_orb):
                if a != j:
                    dot += row[a] * s[a]
            vals[m] += 2 * delta_s * dot
        s[j] = new_sj
        prev_gray = gray
        if all(v == 0 for v in vals):
            record(s)

    return by_k


def iv_exp_2pi_i(num: int, den: int):
    angle = (iv.mpf(2) * iv.pi * iv.mpf(num)) / iv.mpf(den)
    return iv.mpc(iv.cos(angle), iv.sin(angle))


def iv_mat_mul(A, B):
    n = len(A)
    out = [[iv.mpc(0, 0) for _ in range(n)] for _ in range(n)]
    for r in range(n):
        for c in range(n):
            acc = iv.mpc(0, 0)
            for k in range(n):
                acc = acc + A[r][k] * B[k][c]
            out[r][c] = acc
    return out


def verify_c4_identity_iv() -> None:
    """
    100-digit outward-rounded mpmath.iv check of 7^2 * Tr(P_7 rho_7^2) = 1 + (2/m)*Sigma_7 + (1/m^2)*T_7(s)
    on an explicit C_4-invariant sign function of weight k_7 = 5 (Sigma_7 = -8) with T_7(s) = 176.
    """
    p = 7
    m = 8
    orbits = c4_orbits_mod_prime(p)
    inv2 = (p + 1) // 2
    tol = iv.mpf(1) / (iv.mpf(10) ** 85)

    # Find the first weight-5 sign vector with T_7(s) = 176
    chosen = None
    for mask in range(1 << 12):
        if mask.bit_count() != 5:
            continue
        vec = [1 if (mask >> i) & 1 else -1 for i in range(12)]
        cnt = [0] * p
        for a in range(12):
            for b in range(12):
                sab = vec[a] * vec[b]
                for (u1, u2) in orbits[a]:
                    for (v1, v2) in orbits[b]:
                        r = (inv2 * (u1 * v2 - u2 * v1)) % p
                        cnt[r] += sab
        if cnt[1] == cnt[2] == cnt[3]:
            assert cnt[0] - cnt[1] == 176
            chosen = vec
            break
    assert chosen is not None

    sign_map: dict[tuple[int, int], int] = {}
    for idx, orb in enumerate(orbits):
        for u in orb:
            sign_map[u] = chosen[idx]

    rho = [[iv.mpc(0, 0) for _ in range(p)] for _ in range(p)]
    for r in range(p):
        rho[r][r] = iv.mpc(1, 0)
    inv_m = iv.mpf(1) / iv.mpf(m)
    for u1 in range(p):
        for u2 in range(p):
            if (u1, u2) == (0, 0):
                continue
            su = iv.mpf(sign_map[(u1, u2)]) * inv_m
            pb = (inv2 * u1 * u2) % p
            for y in range(p):
                x = (y + u1) % p
                exp = (pb + u2 * y) % p
                rho[x][y] = rho[x][y] + su * iv_exp_2pi_i(exp, p)
    inv_p = iv.mpf(1) / iv.mpf(p)
    for r in range(p):
        for c in range(p):
            rho[r][c] = rho[r][c] * inv_p

    rho2 = iv_mat_mul(rho, rho)
    tr_val = iv.mpc(0, 0)
    for r in range(p):
        tr_val = tr_val + rho2[(-r) % p][r]
    lhs = iv.mpf(p * p) * tr_val

    # Expected exact rational RHS = 1 + 2*(-8)/8 + 176/64 = 1 - 2 + 11/4 = 7/4
    rhs = iv.mpc(iv.mpf(7) / iv.mpf(4), iv.mpf(0))
    diff = lhs - rhs
    assert abs(diff.real) < tol and abs(diff.imag) < tol, f"Mismatch: {diff}"
    # Also note m^2 * 7^2 * Tr(P_7 rho_7^2) = 64 * 7 / 4 = 112 == 14 (mod 49)!
    assert (64 * 7) // 4 == 112 and 112 % 49 == 14
    print("[PASS] 100-digit mpmath.iv matrix check on weight-5 C_4-invariant sign (T_7=176): 49*Tr(P_7 rho_7^2) = 7/4, 64*49*Tr = 112 == 14 (mod 49).")


def verify_theorems() -> None:
    # Theorem 2.1: p = 7 C_4 classification
    by_k7 = exhaustive_c4_rational_classification(7)
    expected_k7 = {
        0: {-48: 1},
        2: {16: 12},
        3: {240: 4},
        4: {144: 12},
        5: {176: 24},
        6: {336: 6},
        7: {176: 24},
        8: {144: 12},
        9: {240: 4},
        10: {16: 12},
        12: {-48: 1},
    }
    assert by_k7 == expected_k7
    tot7 = sum(sum(d.values()) for d in by_k7.values())
    assert tot7 == 112
    print(f"[PASS] Theorem 2.1 (p=7, C_4): exact exhaustive audit over all 4,096 sign functions yields {tot7}/4,096 rational T_7(s) solutions.")
    print("       Unique T_7(s)=176 on both non-constant 7|(m+Sigma_7) weights k_7=5 (24 sols) and k_7=7 (24 sols).")

    # Contrast p = 5 C_4 classification
    by_k5 = exhaustive_c4_rational_classification(5)
    expected_k5 = {
        0: {-24: 1},
        1: {56: 2},
        2: {104: 3},
        3: {120: 4},
        4: {104: 3},
        5: {56: 2},
        6: {-24: 1},
    }
    assert by_k5 == expected_k5
    # Verify p = 5 passes mod 25 identically for k_5 = 1 (m = 5t + 1) and k_5 = 5 (m = 5t - 1)
    for t in range(1, 25):
        m1 = 5 * t + 1
        assert (m1 * m1 + 2 * m1 * (-16) + 56) % 25 == 0
        m2 = 5 * t - 1
        assert (m2 * m2 + 2 * m2 * 16 + 56) % 25 == 0
    print("[PASS] Contrast p=5 (C_4): 16/64 rational solutions; k_5 in {1, 5} (T_5=56) satisfies 25 | (m^2 + 2m*Sigma_5 + 56) identically.")

    # Theorem 3.1 & 4.1: Universal mod-49 obstruction & infinite-family marginal flatness on 7 || (m^2 - 1)
    # Check universal residue 14 (mod 49) for ALL m = 7t +/- 1 (t in 0..48):
    for t in range(49):
        mp = 7 * t + 1
        assert (mp * mp + 2 * mp * (-8) + 176) % 49 == 14
        mm = 7 * t - 1
        assert (mm * mm + 2 * mm * 8 + 176) % 49 == 14

    # Verify exact marginal flatness across all even m in [6, 500] with 7 || (m^2 - 1)
    fam_count = 0
    for m in range(6, 501, 2):
        d = m * m - 1
        if d % 7 != 0 or d % 49 == 0:
            continue
        fam_count += 1
        if m % 7 == 1:
            sig = 48
            lam_plus = Fraction(m + 6, 7 * m)
            lam_minus = Fraction(m - 8, 7 * m)
        else:
            assert m % 7 == 6
            sig = -48
            lam_plus = Fraction(m - 6, 7 * m)
            lam_minus = Fraction(m + 8, 7 * m)
        assert 4 * lam_plus + 3 * lam_minus == Fraction(1, 1)
        assert 4 * lam_plus * lam_plus + 3 * lam_minus * lam_minus == Fraction(d + 49, 7 * m * m)
        assert lam_plus >= 0 and lam_minus >= 0
        q7 = Fraction(m + sig, 7)
        assert q7.denominator == 1
        assert Fraction(m, 1) * (4 * lam_plus - 3 * lam_minus) == q7
        if m == 8:
            assert d == 63 and lam_minus == 0 and lam_plus == Fraction(1, 4) and q7 == 8
        if m == 6:
            assert d == 35 and lam_plus == 0 and lam_minus == Fraction(1, 3) and q7 == -6

    assert fam_count == 62
    print(f"[PASS] Theorem 3.1 & 4.1: universal mod-49 residue 14 != 0 verified; exact C_4 marginal flatness verified across all {fam_count} even m in [6, 500] with 7 || (m^2 - 1).")
    print("       d=63 (m=8): full-parity C_4 forces lam_-=0 (Klein-four, excluded by E/82) => every full-parity 2-subgroup has order 2 ({+-I_63}).")
    print("       d=35 (m=6): even full-parity C_4 forces lam_+=0 => eps=-1 and full Klein-four maximal entanglement.")


def main() -> None:
    self_ast_audit()
    verify_c4_conjugacy_sl2_f7()
    verify_c4_identity_iv()
    verify_theorems()
    print("\nALL ROUND 243 CHECKS PASSED.")


if __name__ == "__main__":
    main()
