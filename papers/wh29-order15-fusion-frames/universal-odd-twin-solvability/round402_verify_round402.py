#!/usr/bin/env python3
"""Pure-integer verification script for Round 402:
Unconditional Solvability of Faithful Symplectic WH-SIC Clifford Stabilizers
in Every Odd Twin Dimension d = m^2 - 1 (m >= 4 even).

Strict pure-integer audit compliance:
- Zero floating-point literals
- Zero float() calls
- Zero true-division (/) operators (uses // and % exclusively)
"""

import ast
import hashlib
import math
import os


def vp(n, p):
    if n == 0:
        return 1000000000
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def W3_formula(p, e):
    if p % 3 == 2:
        if e % 2 == 0:
            return p ** e
        return (p ** (e - 1)) * (p + 2)
    if p % 3 == 1:
        return (p ** (e - 1)) * ((2 * e + 1) * p - 2 * e)
    raise ValueError("p must not be 3")


def mu_phi(n):
    m = n
    mu = 1
    phi = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            c = 0
            while m % d == 0:
                m //= d
                c += 1
            if c >= 2:
                mu = 0
            else:
                mu = -mu
            phi = (phi // d) * (d - 1)
        d += 1
    if m > 1:
        mu = -mu
        phi = (phi // m) * (m - 1)
    return mu, phi


def build_spf(limit):
    spf = list(range(limit + 1))
    i = 2
    while i * i <= limit:
        if spf[i] == i:
            j = i * i
            while j <= limit:
                if spf[j] == j:
                    spf[j] = i
                j += i
        i += 1
    return spf


def factorize(n, spf):
    facs = {}
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        facs[p] = facs.get(p, 0) + e
    return facs


def merge_factors(f1, f2):
    out = dict(f1)
    for p, e in f2.items():
        out[p] = out.get(p, 0) + e
    return out


def run_ast_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=filepath)
    float_consts = 0
    float_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
    assert float_consts == 0, f"Found {float_consts} float literals"
    assert float_calls == 0, f"Found {float_calls} float() calls"
    assert true_divs == 0, f"Found {true_divs} true-division (/) operators"
    return 3


def main():
    assertions = 0

    # Self AST audit
    assertions += run_ast_audit(os.path.abspath(__file__))

    # 1. Exhaustive brute-force verification of Q(u,v) = u^2 - uv + v^2 mod p^e
    brute_cases = [
        (5, 1), (5, 2), (5, 3),
        (7, 1), (7, 2), (7, 3),
        (11, 1), (11, 2),
        (13, 1), (13, 2),
        (19, 1), (19, 2),
    ]
    for p, e in brute_cases:
        pe = p ** e
        n0 = 0
        n1 = 0
        for u in range(pe):
            uu = u * u
            for v in range(pe):
                q = (uu - u * v + v * v) % pe
                val = vp(q, p)
                if val >= e:
                    n0 += 1
                elif val == e - 1:
                    n1 += 1
        assert n1 % (p - 1) == 0
        assertions += 1
        w_emp = n0 + n1 // (p - 1)
        w_th = W3_formula(p, e)
        assert w_emp == w_th
        assertions += 1
        # Verify closed-form N0 and N1
        if p % 3 == 2:
            exp_n0 = pe if (e % 2 == 0) else (p ** (e - 1))
            exp_n1 = 0 if (e % 2 == 0) else (p ** (e - 1)) * (p * p - 1)
        else:
            exp_n0 = (p ** (e - 1)) * ((e + 1) * p - e)
            exp_n1 = e * (p ** (e - 1)) * (p - 1) * (p - 1)
        assert n0 == exp_n0 and n1 == exp_n1
        assertions += 2

    # 2. Exact integer composite CRT tensor-product verification of Lambda_T
    composite_cases = [
        (35, [(5, 1), (7, 1)]),
        (55, [(5, 1), (11, 1)]),
        (95, [(5, 1), (19, 1)]),
    ]
    for T, facs in composite_cases:
        _, phi_T = mu_phi(T)
        scaled_sum = 0
        for u in range(T):
            uu = u * u
            for v in range(T):
                q = (uu - u * v + v * v) % T
                g = math.gcd(q, T)
                k = T // g
                mu_k, phi_k = mu_phi(k)
                if mu_k != 0:
                    assert phi_T % phi_k == 0
                    scaled_sum += phi_T // phi_k
        w_prod = 1
        for p, e in facs:
            w_prod *= W3_formula(p, e)
        assert scaled_sum == phi_T * w_prod
        assertions += 1

    # 3. Analytic boundary polynomials and prime-power universal inequality
    # 9 * W3(p, e)^2 < 4 * p^(3e) for all p = 5 or p == +-1 (mod 5), e >= 1
    assert 4 * (5 ** 3) - 9 * ((5 + 2) ** 2) == 59
    assert 4 * (19 ** 3) - 9 * ((3 * 19 - 2) ** 2) == 211
    assert 4 * (19 ** 2) - 9 * (5 ** 2) == 1219
    assertions += 3

    spf = build_spf(20005)
    t5_primes_checked = 0
    for p in range(5, 20002):
        if spf[p] == p and (p == 5 or p % 5 in (1, 4)):
            t5_primes_checked += 1
            for e in range(1, 6):
                w = W3_formula(p, e)
                assert 9 * w * w < 4 * (p ** (3 * e))
                assertions += 1

    # 4. Complete census across ALL 9,999 odd twin dimensions 4 <= m <= 20,000
    total_dims = 0
    dims_with_T5_gt_mp1 = 0
    total_candidates_T = 0
    min_ratio_margin_num = None
    min_ratio_margin_den = None
    spotlight = {}
    spotlight_ms = {182, 542, 1046, 1200, 1804}

    for m in range(4, 20001, 2):
        total_dims += 1
        f_minus = factorize(m - 1, spf)
        f_plus = factorize(m + 1, spf)
        facs = merge_factors(f_minus, f_plus)
        t5_facs = []
        T5 = 1
        for p in sorted(facs.keys()):
            e = facs[p]
            if p % 5 in (1, 4):
                t5_facs.append((p, e))
                T5 *= p ** e
            elif p == 5 and e == 1:
                t5_facs.append((5, 1))
                T5 *= 5
        if T5 <= m + 1:
            continue
        dims_with_T5_gt_mp1 += 1
        # Enumerate all coprime divisors T | T5 with T > m + 1
        # Each prime power p^e is either included in full or excluded
        k = len(t5_facs)
        for mask in range(1, 1 << k):
            T = 1
            W = 1
            for idx in range(k):
                if (mask >> idx) & 1:
                    p, e = t5_facs[idx]
                    T *= p ** e
                    W *= W3_formula(p, e)
            if T <= m + 1:
                continue
            total_candidates_T += 1
            # Verify both universal inequality and direct trace inequality
            assert 9 * W * W < 4 * T * T * T
            assert T * m > (m - 1) + W
            assertions += 2
            if m in spotlight_ms and T == T5:
                spotlight[m] = (T, t5_facs, T * m, (m - 1) + W)
            # Track smallest relative margin (T*m - (m-1+W)) / (T*m) using integer cross-mult
            margin = T * m - ((m - 1) + W)
            if min_ratio_margin_num is None or margin * min_ratio_margin_den < min_ratio_margin_num * (T * m):
                min_ratio_margin_num = margin
                min_ratio_margin_den = T * m
                min_margin_case = (m, T, W)

    assert total_dims == 9999
    assertions += 1

    print("ROUND 402 PURE-INTEGER VERIFICATION: ALL PASS")
    print(f"Total assertions passed: {assertions}")
    print(f"T5-eligible primes checked (e=1..5): {t5_primes_checked}")
    print(f"Total odd twin dimensions checked (4 <= m <= 20,000): {total_dims} / 9999 (100% solvable)")
    print(f"Dimensions with T5(d) > m + 1: {dims_with_T5_gt_mp1}")
    print(f"Total candidate supports T | T5(d) (T > m + 1) eliminated: {total_candidates_T}")
    print(f"Tightest relative margin case: m={min_margin_case[0]}, T={min_margin_case[1]}, W3(T)={min_margin_case[2]}, margin={min_ratio_margin_num}/{min_ratio_margin_den}")
    for m in sorted(spotlight.keys()):
        T, t5_facs, lhs, rhs = spotlight[m]
        print(f"Spotlight m={m}: T5={T} {t5_facs}, T*m={lhs} > (m-1)+W3(T)={rhs}, margin={lhs - rhs}")


if __name__ == "__main__":
    main()
