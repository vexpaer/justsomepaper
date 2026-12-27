#!/usr/bin/env python3
"""
verify_remainder_cordial_kn.py
Independent verification for the complete resolution of the
Ponraj–Annathurai–Kala (2017) conjecture on remainder cordiality of K_n.
"""

import itertools


def rem_label(x: int, y: int) -> int:
    return x % y if y <= x else y % x


def edge_counts(n: int, perm: tuple[int, ...]) -> tuple[int, int]:
    even_cnt = 0
    odd_cnt = 0
    for i in range(n):
        for j in range(i + 1, n):
            r = rem_label(perm[i], perm[j])
            if r % 2 == 0:
                even_cnt += 1
            else:
                odd_cnt += 1
    return even_cnt, odd_cnt


def canonical_delta(n: int) -> int:
    total = 0
    for a in range(1, n + 1):
        for b in range(a + 1, n + 1):
            total += 1 if (b % a) % 2 == 0 else -1
    return total


def row_sum_direct(n: int, a: int) -> int:
    return sum(1 if (b % a) % 2 == 0 else -1 for b in range(a + 1, n + 1))


def row_sum_formula(n: int, a: int) -> int:
    if n <= a:
        return 0
    if a == 1:
        return n - 1
    if a % 2 == 0:
        return -(n % 2)
    q, r = divmod(n, a)
    return q - 1 - (r % 2)


def main() -> None:
    # 1. Exhaustive permutation check for n = 1..6
    for n in range(1, 7):
        expected = canonical_delta(n)
        for perm in itertools.permutations(range(1, n + 1)):
            e, o = edge_counts(n, perm)
            assert e - o == expected, f"Mismatch at n={n}, perm={perm}: {e-o} != {expected}"
        is_cordial = abs(expected) <= 1
        assert is_cordial == (n <= 3), f"Cordiality mismatch at n={n}"
    print("[PASS] Check 1: Exhaustive bijection invariance & cordiality for n=1..6 (873 permutations)")

    # 2. Exact row-sum formula for all 1 <= a <= n <= 200
    checked_pairs = 0
    for n in range(1, 201):
        for a in range(1, n + 1):
            d = row_sum_direct(n, a)
            f = row_sum_formula(n, a)
            assert d == f, f"Row sum mismatch at n={n}, a={a}: {d} != {f}"
            checked_pairs += 1
    print(f"[PASS] Check 2: Exact row-sum formula verified on {checked_pairs} pairs (1 <= a <= n <= 200)")

    # 3. Universal lower bounds for 4 <= n <= 500
    min_delta = 10**9
    for n in range(4, 501):
        delta = sum(row_sum_formula(n, a) for a in range(1, n + 1))
        if n % 2 == 1:
            lb = (n - 1) - (n // 2)
        else:
            lb = (n - 1) - (((n + 1) // 2) - (((n // 2) + 1) // 2))
        assert delta >= lb >= 2, f"Lower bound failed at n={n}: delta={delta}, lb={lb}"
        min_delta = min(min_delta, delta)
    print(f"[PASS] Check 3: Universal lower bound Delta(n) >= 2 verified for all 4 <= n <= 500 (min Delta = {min_delta})")
    print("ALL_PASSED")


if __name__ == "__main__":
    main()
