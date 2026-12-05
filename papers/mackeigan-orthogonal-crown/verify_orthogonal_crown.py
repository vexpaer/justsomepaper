#!/usr/bin/env python3
"""
Independent zero-dependency verification script for:
Exact Orthogonal Chromatic Number of Crown Graphs K_n x K_2
and Universal Upper Bound for Bipartite Double Cover Graphs G x K_2
(Resolving the Open Problem in Section 2 of Kyle MacKeigan,
Contributions to Discrete Mathematics 20(2), 2025, 354-362, p. 358).
"""

import math
import sys


def N_max_order(k: int) -> int:
    """Maximum n such that K_n x K_2 admits an orthogonal k-colouring."""
    if k <= 1:
        return 0
    if k == 2:
        return 2
    if k == 3:
        return 3
    if k == 4:
        return 5
    if k == 5:
        return 7
    return (k * k) // 4


def exact_ochi_crown(n: int) -> int:
    """Exact orthogonal chromatic number O_chi(K_n x K_2) for all n >= 1."""
    assert n >= 1
    if n <= 2:
        return 2
    if n == 3:
        return 3
    if n <= 5:
        return 4
    if n <= 7:
        return 5
    # Minimal k >= 6 with floor(k^2 / 4) >= n, equivalently ceil(2 * sqrt(n))
    k = math.isqrt(4 * n)
    while (k * k) // 4 < n:
        k += 1
    while k > 6 and ((k - 1) * (k - 1)) // 4 >= n:
        k -= 1
    return k


def construct_param_coloring(p1: int, p2: int, s: int, q1: int, q2: int, t: int, k: int):
    """
    Construct an explicit orthogonal k-colouring of K_n x K_2 from valid
    partition parameters (p1, p2, s, q1, q2, t) with p1+p2+s <= k, q1+q2+t <= k.
    Returns list of pairs [((r0, c0), (r1, c1)), ...] of length n.
    """
    assert p1 + p2 + s <= k and q1 + q2 + t <= k
    pairs = []
    # Shared rows S_R = {p1+p2, ..., p1+p2+s-1}
    if q1 >= 1 and q2 >= 1:
        for a in range(s):
            pairs.append(((p1 + p2 + a, 0), (p1 + p2 + a, q1)))
    # Shared columns S_C = {q1+q2, ..., q1+q2+t-1}
    if p1 >= 1 and p2 >= 1:
        for b in range(t):
            pairs.append(((0, q1 + q2 + b), (p1, q1 + q2 + b)))
    # Pure blocks (P_1 x Q_1) vs (P_2 x Q_2)
    m = min(p1 * q1, p2 * q2)
    for c in range(m):
        r0, c0 = c // q1, c % q1
        r1, c1 = p1 + (c // q2), q1 + (c % q2)
        pairs.append(((r0, c0), (r1, c1)))
    return pairs


def construct_optimal_coloring(n: int, k: int):
    """Construct an explicit orthogonal k-colouring of K_n x K_2 whenever n <= N(k)."""
    assert n <= N_max_order(k)
    if k == 2:
        pairs = construct_param_coloring(0, 0, 2, 1, 1, 0, 2)
    elif k in (3, 4, 5):
        pairs = construct_param_coloring(1, 1, k - 2, 1, 1, k - 2, k)
    else:
        a = k // 2
        b = (k + 1) // 2
        pairs = construct_param_coloring(a, b, 0, b, a, 0, k)
    assert len(pairs) >= n
    return pairs[:n]


def verify_orthogonal_coloring_crown(pairs, k: int) -> bool:
    """Directly verify all axioms of an orthogonal k-colouring on K_n x K_2."""
    n = len(pairs)
    seen = set()
    for i, ((r0, c0), (r1, c1)) in enumerate(pairs):
        if not (0 <= r0 < k and 0 <= c0 < k and 0 <= r1 < k and 0 <= c1 < k):
            return False
        if (r0, c0) in seen:
            return False
        seen.add((r0, c0))
        if (r1, c1) in seen:
            return False
        seen.add((r1, c1))
    # Properness on all edges (i, 0) ~ (j, 1) for i != j
    for i in range(n):
        r0, c0 = pairs[i][0]
        for j in range(n):
            if i == j:
                continue
            r1, c1 = pairs[j][1]
            if r0 == r1 or c0 == c1:
                return False
    return True


def verify_integer_optimization(max_k: int = 40):
    """Exhaustively verify max(u + v + min(p1*q1, p2*q2)) == N(k) for 0 <= k <= max_k."""
    for k in range(max_k + 1):
        best = 0
        best_tuple = None
        for p1 in range(k + 1):
            for p2 in range(k - p1 + 1):
                s = k - p1 - p2
                for q1 in range(k + 1):
                    for q2 in range(k - q1 + 1):
                        t = k - q1 - q2
                        u = s if (q1 >= 1 and q2 >= 1) else 0
                        v = t if (p1 >= 1 and p2 >= 1) else 0
                        val = u + v + min(p1 * q1, p2 * q2)
                        if val > best:
                            best = val
                            best_tuple = (p1, p2, s, q1, q2, t)
        expected = N_max_order(k)
        assert best == expected, f"Mismatch at k={k}: got {best} ({best_tuple}), expected {expected}"


def exhaustive_impossibility_check(n: int, k: int) -> bool:
    """
    Independent graph-level backtracking search (without using our structural theorem)
    checking whether K_n x K_2 admits ANY orthogonal k-colouring.
    Returns True if a colouring exists, False if none exists.
    Uses symmetry breaking on index order of A-pairs (lexicographically increasing).
    """
    coords = [(r, c) for r in range(k) for c in range(k)]
    # We choose pairs (a_i, b_i) for i = 0..n-1 with a_0 < a_1 < ... < a_{n-1}.
    used = [[False] * k for _ in range(k)]
    a_rows = [0] * k  # count of chosen a_j in row r
    a_cols = [0] * k
    b_rows = [0] * k
    b_cols = [0] * k
    chosen = []

    def backtrack(idx: int, start_a: int) -> bool:
        if idx == n:
            return True
        rem = n - idx
        if len(coords) - start_a < rem:
            return False
        for pos_a in range(start_a, len(coords) - rem + 1):
            ra, ca = coords[pos_a]
            if used[ra][ca]:
                continue
            # a_idx cannot share row or col with any previous b_j (j < idx)
            if b_rows[ra] > 0 or b_cols[ca] > 0:
                continue
            used[ra][ca] = True
            a_rows[ra] += 1
            a_cols[ca] += 1
            for rb, cb in coords:
                if used[rb][cb]:
                    continue
                # b_idx cannot share row or col with any previous a_j (j < idx)
                # Note: a_idx itself is currently in a_rows/a_cols, so allowed iff count == (1 if same else 0)
                if a_rows[rb] > (1 if rb == ra else 0):
                    continue
                if a_cols[cb] > (1 if cb == ca else 0):
                    continue
                used[rb][cb] = True
                b_rows[rb] += 1
                b_cols[cb] += 1
                chosen.append(((ra, ca), (rb, cb)))
                if backtrack(idx + 1, pos_a + 1):
                    return True
                chosen.pop()
                b_rows[rb] -= 1
                b_cols[cb] -= 1
                used[rb][cb] = False
            a_rows[ra] -= 1
            a_cols[ca] -= 1
            used[ra][ca] = False
        return False

    return backtrack(0, 0)


def main():
    print("=== 1. Verifying exact constructions for 1 <= n <= 100 ===")
    for n in range(1, 101):
        k = exact_ochi_crown(n)
        pairs = construct_optimal_coloring(n, k)
        assert verify_orthogonal_coloring_crown(pairs, k), f"Construction failed for n={n}, k={k}"
        # Check exact_ochi_crown matches ceil(2*sqrt(n)) for all n >= 8
        if n >= 8:
            ceil_2sqrt = math.ceil(2.0 * math.sqrt(n))
            # Exact integer check for ceil(2*sqrt(n))
            assert (k - 1) ** 2 < 4 * n <= k ** 2, f"Formula mismatch at n={n}: k={k}"
            assert k == ceil_2sqrt
    print("PASS: All explicit orthogonal colourings verified for 1 <= n <= 100.")

    print("=== 2. Verifying integer optimization N(k) for 0 <= k <= 40 ===")
    verify_integer_optimization(40)
    print("PASS: Integer optimization matches N(k) for all 0 <= k <= 40.")

    print("=== 3. Exhaustive graph-level backtracking verification (small cases) ===")
    # Check both existence at N(k) and non-existence at N(k) + 1 for k = 1, 2, 3, 4
    for k in (1, 2, 3, 4):
        nk = N_max_order(k)
        if nk >= 1:
            assert exhaustive_impossibility_check(nk, k) is True, f"Expected colouring for n={nk}, k={k}"
        assert exhaustive_impossibility_check(nk + 1, k) is False, f"Unexpected colouring for n={nk+1}, k={k}"
        print(f"  k={k}: K_{nk} x K_2 colourable = True, K_{nk+1} x K_2 colourable = False (EXACT)")

    print("=== 4. Summary table of O_chi(K_n x K_2) vs MacKeigan's 2n bound ===")
    print(f"{'n':>4} | {'O_chi(K_n x K_2)':>16} | {'ceil(2*sqrt(n))':>15} | {'MacKeigan 2n':>12} | {'Perfect?':>8}")
    print("-" * 66)
    for n in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 25, 100]:
        k = exact_ochi_crown(n)
        c2s = math.ceil(2 * math.sqrt(n))
        perf = "YES" if (2 * n == k * k) else "no"
        print(f"{n:>4} | {k:>16} | {c2s:>15} | {2*n:>12} | {perf:>8}")

    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
