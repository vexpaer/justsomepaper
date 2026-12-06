#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete resolution of
Conjectures 7 and 8 of Tim Lamont-Smith, "Multiplicative Persistence and Absolute
Multiplicative Persistence", Journal of Integer Sequences, Vol. 24 (2021),
Article 21.6.7, p. 22.
"""

import math


def bij_prod(b: int, n: int) -> int:
    """Product of all bijective base-b digits of n >= 1 (digits in {1, ..., b})."""
    assert b >= 1 and n >= 1
    if b == 1:
        return 1
    p = 1
    while n > b:
        q, r = divmod(n - 1, b)
        p *= (r + 1)
        n = q
    return p * n


def bij_pers(b: int, n: int) -> int:
    """Bijective multiplicative persistence of n in bijective base b >= 1."""
    steps = 0
    while n > b:
        n = bij_prod(b, n)
        steps += 1
    return steps


def abs_bij_pers(n: int) -> tuple[int, int]:
    """Return (absBijPers(n), witnessing_base) over all bijective bases b >= 1."""
    if n <= 1:
        return 0, 1
    best_p, best_b = 0, 1
    for b in range(1, n):
        p = bij_pers(b, n)
        if p > best_p:
            best_p, best_b = p, b
    return best_p, best_b


def main() -> None:
    print("=== 1. Exhaustive Verification of the Three Drop Bounds ===")
    for b in range(1, 26):
        for n in range(b + 1, 1001):
            p = bij_prod(b, n)
            assert 1 <= p
            assert p + b <= n
            assert (b + 1) * p <= b * n
            if n > 2 * b * b + b:
                assert p + b * b + b <= n
    print("  Verified bijProd_add_base_le, mul_bijProd_le, and drop_ge_sq_add_base for b=1..25, n<=1000.")

    print("\n=== 2. Base 1 and Base 2 Universal Persistence Bounds ===")
    for n in range(1, 2001):
        assert bij_pers(1, n) <= 1
        assert bij_pers(2, n) <= 2
    for k in range(1, 16):
        assert bij_prod(2, 2 ** k) == 2
    print("  Verified bijPers(1, n) <= 1, bijPers(2, n) <= 2 for n<=2000, and bijProd(2, 2^k) = 2.")

    print("\n=== 3. Exact Verification of Conjecture 7 (n <= 1000, all bases 1 <= b < n) ===")
    levels: dict[int, list[int]] = {}
    for n in range(1, 1001):
        ap, _ = abs_bij_pers(n)
        levels.setdefault(ap, []).append(n)
        if ap >= 1:
            assert n >= ap * (ap + 1), f"Violation at n={n}, ap={ap}"
    for a in range(1, 32):
        n0 = a * (a + 1)
        if n0 <= 1000:
            assert bij_pers(a, n0) == a
            ap0, _ = abs_bij_pers(n0)
            assert ap0 == a
            assert min(levels[a]) == n0
    print(f"  Verified exact minimum n = a(a+1) and absBijPers(a(a+1)) = a for all a = 1..31 (n <= 1000).")
    for a in range(1, 7):
        ns = levels[a]
        print(f"    level a={a}: min={min(ns)}, max_in_1000={max(ns)}, count_in_1000={len(ns)}")
    # Match paper's explicit example for a = 1: min = 2, max = 7, total = 5 (Table 41 & p. 22)
    assert min(levels[1]) == 2 and max(levels[1]) == 7 and len(levels[1]) == 5
    print("  Exact match with Lamont-Smith p. 22 & Table 41 for a=1: min=2, max=7, count=5.")

    print("\n=== 4. Constructive Verification of Conjecture 8 Orbit Bound ===")
    for a in range(1, 5):
        q = a + 2
        bound = q * q * math.factorial(q)
        # Test 200 consecutive values starting at bound + 1
        for n in range(bound + 1, bound + 201):
            b = (n + q - 1) // q
            p = bij_pers(b, n)
            assert p >= a + 1, f"Orbit bound failed at a={a}, n={n}, b={b}, p={p}"
        print(f"  a={a}: bound = (a+2)^2*(a+2)! = {bound:,}; verified bijPers(ceil(n/{q}), n) >= {a+1} "
              f"for all n in [{bound+1:,}, {bound+200:,}].")

    print("\nALL CHECKS PASSED SUCCESSFULLY!")


if __name__ == "__main__":
    main()
