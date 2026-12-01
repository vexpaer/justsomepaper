#!/usr/bin/env python3
"""
Independent Computational Verification for the Disproof of Conjecture 3.1 of
Brualdi, Cao, and Goldwasser, "Permutation forcing (0, 1)-matrices",
Australasian Journal of Combinatorics, Vol. 95(2) (2026), pp. 201-213.

Verifies:
  1. Exhaustive verification (over all n! permutations and all r x (n-r)
     submatrices) for all (n, k) with 5 <= k <= n - 2 and n <= 9 that our
     explicit matrix M(n, k) is:
       - a (0, 1)-matrix with nonzero permanent,
       - 12...k-permutation forcing,
       - fully indecomposable, and
       - has Z(n, k) = g(n, k) - floor((k - 3) / 2) < g(n, k) zeros.
  2. Direct matrix construction and zero-count verification for all
     5 <= k <= 30 and k + 2 <= n <= 40, confirming exact formula parity
     Z(n, k) = n(k - 2) - (b*m + k - 4) = g(n, k) - floor((k - 3) / 2).
"""

import itertools


def f_bound(n: int, k: int) -> int:
    return n * (k - 2) - (k * (k - 3)) // 2


def g_bound(n: int, k: int) -> int:
    return n * (k - 2) - (k * k - 8) // 4


def build_counterexample(n: int, k: int):
    """
    Construct the n x n (0, 1)-matrix M(n, k) for 5 <= k <= n - 2.
    Parameters:
      m = ceil((k - 1) / 2) = k // 2
      b = floor((k - 1) / 2) = (k - 1) // 2
      c = n - k >= 2
      r = n - m - 2 = c + b - 1
    """
    assert k >= 5 and n >= k + 2
    m = k // 2
    b = (k - 1) // 2
    assert m + b == k - 1 and m >= 2 and b >= 2
    c = n - k
    r = n - m - 2
    assert r == c + b - 1

    A = [[0] * n for _ in range(n)]
    # Top band: rows 0, 1 have 1's in columns 0 .. n-b-1
    for i in range(2):
        for j in range(n - b):
            A[i][j] = 1
    # Middle band: rows 2 + t (0 <= t < m) have 1's in columns c+t, c+t+1
    for t in range(m):
        A[2 + t][c + t] = 1
        A[2 + t][c + t + 1] = 1
    # Bottom band: rows m + 2 + u (0 <= u < r)
    for u in range(r):
        i = m + 2 + u
        # All 1's in columns 0 .. n-b-1
        for j in range(n - b):
            A[i][j] = 1
        # Column n - b: 1 iff u <= c - 1 (= r - b)
        if u <= c - 1:
            A[i][n - b] = 1
        # Columns n - b + v (1 <= v < b): 1 iff u in {c - 1 + v - 1, c - 1 + v}
        for v in range(1, b):
            if u == c - 1 + v - 1 or u == c - 1 + v:
                A[i][n - b + v] = 1
    return A


def lis_length(perm) -> int:
    tails = []
    for x in perm:
        lo, hi = 0, len(tails)
        while lo < hi:
            mid = (lo + hi) // 2
            if tails[mid] < x:
                lo = mid + 1
            else:
                hi = mid
        if lo == len(tails):
            tails.append(x)
        else:
            tails[lo] = x
    return len(tails)


def is_fully_indecomposable(A) -> bool:
    n = len(A)
    for r in range(1, n):
        for rows in itertools.combinations(range(n), r):
            zero_cols = sum(
                1 for col in range(n) if all(A[i][col] == 0 for i in rows)
            )
            if zero_cols >= n - r:
                return False
    return True


def explicit_witness_perm(n: int, k: int):
    """Explicit permutation pi_0 with A[i][pi_0[i]] == 1 for all i."""
    m = k // 2
    b = (k - 1) // 2
    c = n - k
    r = n - m - 2
    pi = [0] * n
    pi[0] = 0
    pi[1] = 1
    for t in range(m):
        pi[2 + t] = c + t
    for u in range(c - 2):
        pi[m + 2 + u] = 2 + u
    pi[m + 2 + (c - 2)] = c + m
    for v in range(b):
        pi[m + 2 + (c - 1) + v] = n - b + v
    assert len(set(pi)) == n and all(0 <= x < n for x in pi)
    return pi


def verify_exhaustive(n: int, k: int):
    A = build_counterexample(n, k)
    zeros = sum(1 for i in range(n) for j in range(n) if A[i][j] == 0)
    f_val = f_bound(n, k)
    g_val = g_bound(n, k)
    gap = (k - 3) // 2
    assert zeros == g_val - gap and zeros < g_val

    # Check explicit witness permutation
    pi0 = explicit_witness_perm(n, k)
    assert all(A[i][pi0[i]] == 1 for i in range(n))
    assert lis_length(pi0) >= k

    # Exhaustive check over all n! permutations
    perm_count = 0
    for p in itertools.permutations(range(n)):
        if all(A[i][p[i]] == 1 for i in range(n)):
            perm_count += 1
            assert lis_length(p) >= k, f"Non-forcing perm {p} for (n={n}, k={k})"
    assert perm_count >= 1

    # Exhaustive check of full indecomposability
    assert is_fully_indecomposable(A), f"Not fully indecomposable for (n={n}, k={k})"
    print(
        f"[PASS] Exhaustive M({n},{k}): zeros={zeros}, f={f_val}, g={g_val}, "
        f"gap={g_val - zeros}, per={perm_count}, FID=True, 12..{k}-forcing=True"
    )


def main():
    # 1. Exhaustive verification for all 5 <= k <= n - 2 with n <= 9
    for n in range(7, 10):
        for k in range(5, n - 1):
            verify_exhaustive(n, k)

    # 2. Large-range formula & witness-permutation check
    checked_large = 0
    for k in range(5, 31):
        for n in range(k + 2, 41):
            A = build_counterexample(n, k)
            zeros = sum(1 for i in range(n) for j in range(n) if A[i][j] == 0)
            g_val = g_bound(n, k)
            gap = (k - 3) // 2
            assert zeros == g_val - gap and zeros < g_val
            pi0 = explicit_witness_perm(n, k)
            assert all(A[i][pi0[i]] == 1 for i in range(n))
            checked_large += 1
    print(
        f"[PASS] Formula & witness-permutation check across {checked_large} pairs "
        f"(5 <= k <= 30, k + 2 <= n <= 40): zeros == g(n,k) - floor((k-3)/2) < g(n,k)"
    )
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
