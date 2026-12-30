#!/usr/bin/env python3
"""
Pure-integer, AST-audited verification certificate for Round 391:
Exact Linear Diagonal Weil Operators, Cyclotomic Disjointness, and
Higher-Order C_{2^r} / Q_{2^{r+1}} Collapse on p == 1 (mod 8) Odd Twin WH-SIC Dimensions.

Author: Ximing Wang (South China University of Technology)
Status: Unformalized (no Lean 4 formalization)
Zero float/complex arithmetic; deterministic pure-integer replay.
"""

import ast
import pathlib


def ast_audit_pure_integer(path: str) -> None:
    tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in {"math", "cmath", "numpy", "scipy", "decimal"}, (
                    f"Forbidden import: {alias.name}"
                )
        if isinstance(node, ast.ImportFrom):
            assert node.module not in {"math", "cmath", "numpy", "scipy", "decimal"}, (
                f"Forbidden import-from: {node.module}"
            )
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Float/complex literal found: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError("True division '/' found; use exact integer '//'")
        if isinstance(node, ast.Name) and node.id in {"float", "complex"}:
            # Allow string mentions only; disallow float()/complex() calls
            pass
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex"}, (
                f"Forbidden call: {node.func.id}"
            )


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n: int) -> dict:
    f = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def coprime_splits(n: int) -> list:
    """Return all coprime factorizations (S, T) with S*T = n and 3 <= S < T."""
    f = factorize(n)
    pps = [p ** e for p, e in sorted(f.items())]
    k = len(pps)
    splits = []
    for mask in range(1, (1 << k) - 1):
        S = 1
        for i in range(k):
            if (mask >> i) & 1:
                S *= pps[i]
        T = n // S
        if 3 <= S < T:
            splits.append((S, T))
    splits.sort()
    return splits


def v2(n: int) -> int:
    assert n != 0
    x = abs(n)
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def check_1_diag_weil_exponent_identity() -> str:
    """
    Pure-integer mod-p verification of Proposition 1:
    For all primes p == 1 (mod 4), p <= 41, and every lambda in F_p^* of order 2^r >= 4:
      1) Unique k in F_p with lambda*(k - a) == k (mod p) for all (a, b) in F_p^2;
      2) Exact exponent congruence: 2^{-1}*a*b - b*k == -(lambda+1)/(2*(lambda-1)) * a*b (mod p);
      3) c_lambda != 0 (mod p).
    Also verify the exact mod-16 double-kill identity S_p == 8 (mod 16) for {S, T} == {3, 5} (mod 8).
    """
    checked_pairs = 0
    checked_lambdas = 0
    primes = [5, 13, 17, 29, 37, 41]
    for p in primes:
        assert is_prime(p) and p % 4 == 1
        inv2 = (p + 1) // 2
        vp = v2(p - 1)
        # Collect all elements of exact order 2^r for 2 <= r <= vp
        for lam in range(2, p - 1):
            # Check if lam^(2^vp) == 1 and lam^2 != 1
            if pow(lam, 1 << vp, p) != 1 or pow(lam, 2, p) == 1:
                continue
            checked_lambdas += 1
            c_lam = (-(lam + 1) * pow(2 * (lam - 1), -1, p)) % p
            assert c_lam != 0
            for a in range(p):
                ks = [k for k in range(p) if (lam * (k - a)) % p == k]
                assert len(ks) == 1
                k = ks[0]
                for b in range(p):
                    lhs = (inv2 * a * b - b * k) % p
                    rhs = (c_lam * a * b) % p
                    assert lhs == rhs
                    checked_pairs += 1

    # Verify mod-16 identity for {S, T} == {3, 5} (mod 8) in Case I (p == 1 mod 8, ST == p - 2)
    mod16_checked = 0
    for S in range(1, 16, 2):
        for T in range(1, 16, 2):
            if {S % 8, T % 8} != {3, 5}:
                continue
            p_mod16 = (S * T + 2) % 16
            assert p_mod16 in (1, 9)  # p == 1 mod 8 automatically
            for sigma in (1, -1):
                Sp_mod16 = (sigma * p_mod16 * (S + T) - (p_mod16 - 1)) % 16
                assert Sp_mod16 == 8
                mod16_checked += 1

    return (
        f"CHECK_1_DIAG_WEIL_EXPONENT_IDENTITY: PASS "
        f"(primes={len(primes)}, lambdas={checked_lambdas}, "
        f"checked_pairs={checked_pairs}, mod16_35_identities={mod16_checked})"
    )


def check_2_case_i_p1mod8_collapse() -> str:
    """
    Exhaustive pure-integer certification of Theorem 3 and Corollary 4
    over all Case I prime-side k >= 3 twins with p = m + 1 == 1 (mod 8), 4 <= m <= 20000.
    """
    total = 0
    p1mod16 = 0
    strict_collapse = 0
    to_H2_div_8 = 0
    to_H2_div_16 = 0
    max_collapse = (0, None)
    a255_info = None

    for m in range(4, 20001, 2):
        p = m + 1
        if not is_prime(p) or p % 8 != 1:
            continue
        splits = coprime_splits(m - 1)
        if not splits:
            continue
        total += 1
        vp = v2(p - 1)
        if vp >= 4:
            p1mod16 += 1
        amb_G_log2 = vp + 1  # |Syl_2(SL(2, F_p))| = 2^{vp+1}
        max_G_log2 = 2       # C_4 always unexcluded by this theorem

        for S, T in splits:
            d_pp = (S + 1) * (T + 1) // 4
            d_mm = (S - 1) * (T - 1) // 4
            assert d_pp + d_mm == m // 2
            r_star = max(v2(S - 1), v2(S + 1))
            assert r_star >= 2

            max_C = 2
            max_Q = 2
            for sigma in (1, -1):
                Sp = sigma * p * (S + T) - (p - 1)
                # Q_8 obstruction: n_orb = (p^2 - 1)/8 is even, so Q_8 forces 16 | S_p
                if Sp % 16 == 0:
                    max_Q = max(max_Q, 3)

                for r in range(3, vp + 1):
                    mod = (1 << r) * (p - 1)
                    rem = Sp % mod
                    if rem > mod // 2:
                        rem -= mod
                    # C_{2^r} requires |N_0(h)| <= 2(p-1)
                    if abs(rem) <= 2 * (p - 1):
                        # Verify uniqueness of c = -1 and t_0 = 0
                        assert (S + T) % (1 << r) == 0
                        assert rem == -(p - 1) + sigma * (S + T)
                        Nbar = (Sp - rem) // (p - 1)
                        assert Nbar == sigma * (S + T)
                        assert (m + rem - Nbar) == 0  # t_0 == 0 identically!

                        # Fourier multiplicity condition: 2^{r-1} | d_pp and 2^{r-1} | d_mm
                        div_ok = (d_pp % (1 << (r - 1)) == 0 and d_mm % (1 << (r - 1)) == 0)
                        cong_ok = (r <= r_star)
                        assert div_ok == cong_ok
                        if div_ok:
                            max_C = max(max_C, r)
                            if rem % (1 << (r + 1)) == 0:
                                max_Q = max(max_Q, r + 1)

            # Verify Corollary 4 ({3, 5} mod 8 double-kill)
            if {S % 8, T % 8} == {3, 5}:
                assert r_star == 2
                assert max_C == 2 and max_Q == 2

            max_G_log2 = max(max_G_log2, max_C, max_Q)

        if m == 16:
            assert p == 17 and amb_G_log2 == 5 and max_G_log2 == 2
            a255_info = (m, p, amb_G_log2, max_G_log2)

        if max_G_log2 < amb_G_log2:
            strict_collapse += 1
            diff = amb_G_log2 - max_G_log2
            if diff > max_collapse[0]:
                max_collapse = (diff, (m, p, amb_G_log2, max_G_log2, splits))
        if max_G_log2 <= 2:
            to_H2_div_8 += 1
        if max_G_log2 <= 3:
            to_H2_div_16 += 1

    assert a255_info == (16, 17, 5, 2)
    return (
        f"CHECK_2_CASE_I_P1MOD8_COLLAPSE: PASS "
        f"(total={total}, p1mod16={p1mod16}, strict={strict_collapse}, "
        f"H2_div_8={to_H2_div_8}, H2_div_16={to_H2_div_16}, "
        f"A255={a255_info}, max_collapse={max_collapse})"
    )


def check_3_case_ii_p1mod8_collapse() -> str:
    """
    Exhaustive pure-integer certification of Theorem 5
    over all Case II prime-side k >= 3 twins with p = m - 1 == 1 (mod 8), 4 <= m <= 20000, sigma_M = -1.
    """
    total = 0
    p1mod16 = 0
    strict_collapse = 0
    max_collapse = (0, None)
    c8_sign_locks_checked = 0

    for m in range(4, 20001, 2):
        p = m - 1
        if not is_prime(p) or p % 8 != 1:
            continue
        splits = coprime_splits(m + 1)
        if not splits:
            continue
        total += 1
        vp = v2(p - 1)
        if vp >= 4:
            p1mod16 += 1
        amb_G_log2 = vp + 1
        max_G_log2 = 2

        for S, T in splits:
            d_pm = (S + 1) * (T - 1) // 4
            d_mp = (S - 1) * (T + 1) // 4
            assert d_pm + d_mp == m // 2
            assert (d_pm + d_mp) % 2 == 1  # opposite parity always!

            c8_allowed_sigmas = []
            for sigma in (1, -1):
                r_plus = d_pm if sigma == 1 else d_mp
                r_minus = d_mp if sigma == 1 else d_pm
                Sp = sigma * p * (T - S) - (p + 1)

                # Q_8 requires r_minus even and 16 | S_p
                if r_minus % 2 == 0 and Sp % 16 == 0:
                    max_G_log2 = max(max_G_log2, 3)

                for r in range(3, vp + 1):
                    mod = (1 << r) * (p - 1)
                    rem = Sp % mod
                    if rem > mod // 2:
                        rem -= mod
                    if abs(rem) <= 2 * (p - 1):
                        # Verify uniqueness of c = +1 and t_0 = +1
                        assert (sigma * (T - S) - 2) % (1 << r) == 0
                        assert rem == (p - 1) + sigma * (T - S) - 2
                        Nbar = (Sp - rem) // (p - 1)
                        assert Nbar == sigma * (T - S) - 2
                        assert (m + rem - Nbar) == 2 * p  # t_0 == +1 identically!

                        # Fourier multiplicity condition
                        step = 1 << (r - 1)
                        if r_minus % step == 0 and (r_plus - 1) % step == 0:
                            m_odd = r_minus // step
                            m_even_nz = (r_plus - 1) // step
                            m_0 = m_even_nz + 1
                            assert m_odd >= 0 and m_even_nz >= 0 and m_0 >= 1
                            max_G_log2 = max(max_G_log2, r)
                            if r == 3:
                                c8_allowed_sigmas.append(sigma)
                            if rem % (1 << (r + 1)) == 0:
                                max_G_log2 = max(max_G_log2, r + 1)

            # Verify C_8 uniquely locks sigma_{Sp} (at most 1 sign allowed)
            assert len(c8_allowed_sigmas) == 1
            c8_sign_locks_checked += 1

        if max_G_log2 < amb_G_log2:
            strict_collapse += 1
            diff = amb_G_log2 - max_G_log2
            if diff > max_collapse[0]:
                max_collapse = (diff, (m, p, amb_G_log2, max_G_log2, splits))

    return (
        f"CHECK_3_CASE_II_P1MOD8_COLLAPSE: PASS "
        f"(total={total}, p1mod16={p1mod16}, strict={strict_collapse}, "
        f"c8_sign_locks={c8_sign_locks_checked}, max_collapse={max_collapse})"
    )


def main() -> None:
    ast_audit_pure_integer(__file__)
    print(check_1_diag_weil_exponent_identity())
    print(check_2_case_i_p1mod8_collapse())
    print(check_3_case_ii_p1mod8_collapse())
    print("ALL_CHECKS_PASSED: ROUND 391 VERIFIED")


if __name__ == "__main__":
    main()
