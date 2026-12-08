#!/usr/bin/env python3
"""
Independent zero-dependency verification suite for Srivastav & Srivastav (2026),
Utilitas Mathematica 129, Problems 8.6 and 8.5:
  1. Exhaustive / constructive verification of the Problem 8.6 existence dichotomy
     for (n, q) in small regimes, including impossibility for n=2 (q<=5) and (3,2).
  2. Exact n=2 type-mixing regularity spectrum for even q=2m (6 <= q <= 14) and
     odd q=2m+1 (7 <= q <= 15).
  3. Explicit rho < q witness at (n, q) = (4, 4), rho = 3, and general (n, q)
     constructions for n >= 4 and n = 3, q >= 3.
  4. Problem 8.5 weighted residue obstruction on loopless digraphs for 1 <= n <= a
     with gcd(a, b) = 1, plus sharpness at n = a + 1, b = 1.
"""

from collections import Counter
from itertools import combinations, product
import math


def all_blocks(n, q):
    """All weak compositions of q into n parts."""
    if n == 0:
        return [()] if q == 0 else []
    if n == 1:
        return [(q,)]
    res = []
    for x in range(q + 1):
        for rest in all_blocks(n - 1, q - x):
            res.append((x,) + rest)
    return res


def mtype(b):
    return tuple(sorted(b, reverse=True))


def is_regular(blocks, n):
    if not blocks:
        return None
    totals = [sum(b[i] for b in blocks) for i in range(n)]
    return totals[0] if len(set(totals)) == 1 else None


def is_type_mixing(C, U):
    by_type_in = {}
    by_type_out = {}
    for b in U:
        t = mtype(b)
        if b in C:
            by_type_in.setdefault(t, []).append(b)
        else:
            by_type_out.setdefault(t, []).append(b)
    split_types = [t for t in by_type_in if t in by_type_out]
    return len(split_types) >= 2


def test_suite_1_problem86_small_impossibility():
    print("Suite 1: Problem 8.6 small-parameter impossibility & (4,2) witness...")
    # n=2, 2 <= q <= 5: no type-mixing regular class with regular complement
    for q in range(2, 6):
        U = all_blocks(2, q)
        found = False
        for r in range(1, len(U)):
            for sub in combinations(U, r):
                C = set(sub)
                rho = is_regular(C, 2)
                if rho is not None and is_regular(set(U) - C, 2) is not None:
                    if is_type_mixing(C, U):
                        found = True
                        break
            if found:
                break
        assert not found, f"Unexpected type-mixing decomposition at (2, {q})"

    # (3, 2): exhaustive check over all subsets of the 6 blocks
    U32 = all_blocks(3, 2)
    assert len(U32) == 6
    for r in range(1, len(U32)):
        for sub in combinations(U32, r):
            C = set(sub)
            if is_regular(C, 3) is not None and is_regular(set(U32) - C, 3) is not None:
                assert not is_type_mixing(C, U32), "Unexpected type-mixing at (3,2)"

    # (4, 2): explicit witness [(2,0,0,0), (0,1,1,0), (0,1,0,1), (0,0,1,1)]
    U42 = all_blocks(4, 2)
    C42 = {(2, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)}
    assert is_regular(C42, 4) == 2
    assert is_regular(set(U42) - C42, 4) is not None
    assert is_type_mixing(C42, U42)
    print("  [PASS] Suite 1")


def test_suite_2_problem86_existence_constructions():
    print("Suite 2: Problem 8.6 general existence constructions...")
    # n >= 4, q >= 2, (n,q) != (4,2)
    for n in range(4, 8):
        for q in range(2, 7):
            if (n, q) == (4, 2):
                continue
            U = all_blocks(n, q)
            C = set()
            b0 = (q,) + (0,) * (n - 1)
            b1 = (0, q) + (0,) * (n - 2)
            C.add(b0)
            C.add(b1)
            for i in range(2, n):
                nxt = i + 1 if i + 1 < n else 2
                vec = [0] * n
                vec[i] = q - 1
                vec[nxt] = 1
                C.add(tuple(vec))
            assert len(C) == n
            assert is_regular(C, n) == q
            assert is_regular(set(U) - C, n) is not None
            assert is_type_mixing(C, U)

    # n = 3, q >= 3
    for q in range(3, 10):
        U = all_blocks(3, q)
        C = {(q, 0, 0), (0, q - 1, 1), (0, 1, q - 1)}
        assert is_regular(C, 3) == q
        assert is_regular(set(U) - C, 3) is not None
        assert is_type_mixing(C, U)

    # rho < q witness at (4, 4), rho = 3
    U44 = all_blocks(4, 4)
    C44 = {(3, 1, 0, 0), (0, 2, 2, 0), (0, 0, 1, 3)}
    assert is_regular(C44, 4) == 3
    assert is_regular(set(U44) - C44, 4) is not None
    assert is_type_mixing(C44, U44)
    print("  [PASS] Suite 2")


def test_suite_3_n2_spectrum():
    print("Suite 3: Problem 8.6 exact n=2 regularity spectrum...")
    # Even q = 2m >= 6
    for m in range(3, 8):
        q = 2 * m
        U = all_blocks(2, q)
        expected = {j * m for j in range(3, 2 * m - 1)}
        attained = set()
        for j in range(3, 2 * m - 1):
            if j % 2 == 1:
                t = (j - 3) // 2
                L = [0, m + 1, 2 * m - 1]
            else:
                t = (j - 4) // 2
                L = [0, m, m + 1, 2 * m - 1]
            for i in range(t):
                x = 2 + i
                L.extend([x, q - x])
            assert len(L) == len(set(L)) == j
            assert sum(L) == j * m
            C = {(x, q - x) for x in L}
            rho = is_regular(C, 2)
            assert rho == j * m
            assert is_regular(set(U) - C, 2) is not None
            assert is_type_mixing(C, U)
            attained.add(rho)
        assert attained == expected

    # Odd q = 2m + 1 >= 7
    for m in range(3, 8):
        q = 2 * m + 1
        U = all_blocks(2, q)
        expected = {j * q for j in range(2, m)}
        attained = set()
        for j in range(2, m):
            t = j - 2
            L = [0, 3, 2 * m - 1, 2 * m]
            for i in range(t):
                x = 4 + i
                L.extend([x, q - x])
            assert len(L) == len(set(L)) == 2 * j
            assert sum(L) == j * q
            C = {(x, q - x) for x in L}
            rho = is_regular(C, 2)
            assert rho == j * q
            assert is_regular(set(U) - C, 2) is not None
            assert is_type_mixing(C, U)
            attained.add(rho)
        assert attained == expected

    # Exhaustive spectrum check at q=6 (m=3) and q=7 (m=3)
    for q, exp_set in [(6, {9, 12}), (7, {14})]:
        U = all_blocks(2, q)
        obs = set()
        for r in range(1, len(U)):
            for sub in combinations(U, r):
                C = set(sub)
                rho = is_regular(C, 2)
                if rho is not None and is_regular(set(U) - C, 2) is not None:
                    if is_type_mixing(C, U):
                        obs.add(rho)
        assert obs == exp_set, f"q={q}: got {obs}, expected {exp_set}"
    print("  [PASS] Suite 3")


def test_suite_4_problem85_two_part():
    print("Suite 4: Problem 8.5 weighted residue obstruction & sharpness...")
    # Exhaustive over small digraphs with 1 <= n <= a, gcd(a, b) = 1
    for a, b in [(3, 1), (3, 2), (4, 1), (4, 3)]:
        for n in range(1, a + 1):
            edges = [(i, j) for i in range(n) for j in range(n) if i != j]
            for mask in range(1 << len(edges)):
                outd = [0] * n
                ind = [0] * n
                for k, (i, j) in enumerate(edges):
                    if (mask >> k) & 1:
                        outd[i] += 1
                        ind[j] += 1
                w = [a * outd[v] + b * ind[v] for v in range(n)]
                if len(set(w)) == 1:
                    rho = w[0]
                    assert rho % (a + b) == 0, f"Obstruction violated: a={a}, b={b}, n={n}, rho={rho}"

    # Sharpness at n = a + 1, b = 1 for 2 <= a <= 30
    for a in range(2, 31):
        n = a + 1
        outd = [1 if v < a else 0 for v in range(n)]
        ind = [0 if v < a else a for v in range(n)]
        w = [a * outd[v] + 1 * ind[v] for v in range(n)]
        assert all(val == a for val in w)
        assert a % (a + 1) != 0
    print("  [PASS] Suite 4")


if __name__ == "__main__":
    test_suite_1_problem86_small_impossibility()
    test_suite_2_problem86_existence_constructions()
    test_suite_3_n2_spectrum()
    test_suite_4_problem85_two_part()
    print("ALL 4 VERIFICATION SUITES PASSED!")
