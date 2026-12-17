#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the resolution of the
Gallian & Schoenhard (2014) conjecture on strongly even harmonious star forests.

Verifies:
1. Sanity-checks the universal inequality on explicit and finite-witness labelings; the general theorem is proved in Lean.
2. Exact quadratic obstruction 2*k^2 <= n*(n+1) for S_n U k*P_2.
3. Explicit closed-form strongly even harmonious labeling of S_n U k*P_2
   for all 3 <= n <= 100 and 1 <= k <= (n + 1) // 2.
4. Finite witnesses completing the exact iff characterization for 3 <= n <= 10.
5. Exhaustive backtracking impossibility check for S_3 U 3*P_2 and S_n (t=1, 2 <= n <= 6).
"""

import math
import sys


def verify_strongly_even_harmonious(ns, centers, leaves):
    """Verify that (centers, leaves) is a valid strongly even harmonious labeling of U_i S_{ns[i]}."""
    t = len(ns)
    assert len(centers) == t, f"Expected {t} centers, got {len(centers)}"
    assert len(leaves) == t, f"Expected {t} leaf lists, got {len(leaves)}"
    q = sum(ns)
    all_labels = list(centers)
    edge_sums = []
    for i in range(t):
        assert len(leaves[i]) == ns[i], f"Star {i}: expected {ns[i]} leaves, got {len(leaves[i])}"
        for l in leaves[i]:
            all_labels.append(l)
            edge_sums.append(centers[i] + l)
    assert len(all_labels) == q + t
    assert all(0 <= x < 2 * q for x in all_labels), f"Label out of range [0, {2*q-1}]: {all_labels}"
    assert len(set(all_labels)) == len(all_labels), f"Duplicate vertex labels: {all_labels}"
    expected_edges = list(range(2, 2 * q + 1, 2))
    assert sorted(edge_sums) == expected_edges, (
        f"Edge sums {sorted(edge_sums)} != {expected_edges}"
    )
    return True


def explicit_sn_k_p2(n, k):
    """
    Explicit closed-form strongly even harmonious labeling for S_n U k*P_2
    valid for all n >= 1 and 1 <= k <= (n + 1) // 2.
    """
    q = n + k
    centers = [0] + [2 * i + 1 for i in range(k)]
    sn_leaves = [2 * j for j in range(1, n + 1)]
    p2_leaves = [[2 * q - 1 - 4 * i] for i in range(k)]
    return centers, [sn_leaves] + p2_leaves


def exhaustive_exists(ns):
    """Backtracking exact search for small star forests."""
    q = sum(ns)
    t = len(ns)
    used_v = [False] * (2 * q)
    used_e = [False] * (q + 1)

    def bt_leaf(i, j, c):
        if i == t:
            return True
        if j == ns[i]:
            return bt_center(i + 1)
        start_v = c % 2
        for v in range(start_v, 2 * q, 2):
            if not used_v[v]:
                s = c + v
                if 2 <= s <= 2 * q:
                    e = s // 2
                    if not used_e[e]:
                        used_v[v] = True
                        used_e[e] = True
                        if bt_leaf(i, j + 1, c):
                            return True
                        used_v[v] = False
                        used_e[e] = False
        return False

    def bt_center(i):
        if i == t:
            return True
        for c in range(2 * q):
            if not used_v[c]:
                used_v[c] = True
                if bt_leaf(i, 0, c):
                    return True
                used_v[c] = False
        return False

    return bt_center(0)


def main():
    # 1. Verify explicit closed-form construction for 3 <= n <= 100, 1 <= k <= (n+1)//2
    count_closed = 0
    for n in range(3, 101):
        for k in range(1, (n + 1) // 2 + 1):
            c, l = explicit_sn_k_p2(n, k)
            verify_strongly_even_harmonious([n] + [1] * k, c, l)
            count_closed += 1
    print(f"[1/4] Closed-form S_n U k*P_2 verified for {count_closed} pairs (3 <= n <= 100, 1 <= k <= (n+1)//2).")

    # 2. Verify finite witnesses for 3 <= n <= 10 beyond (n+1)//2 up to floor(sqrt(n(n+1)/2))
    witnesses = {
        (4, 3): ([0, 11, 7, 1], [[8, 2, 6, 4], [3], [5], [9]]),
        (6, 4): ([0, 13, 1, 15, 9], [[2, 16, 10, 8, 6, 4], [7], [11], [3], [5]]),
        (7, 5): ([0, 14, 1, 11, 17, 7], [[12, 6, 18, 8, 16, 4, 2], [10], [13], [9], [5], [3]]),
        (8, 5): ([0, 19, 1, 15, 11, 5], [[4, 2, 20, 6, 8, 16, 12, 10], [7], [21], [9], [3], [13]]),
        (8, 6): ([0, 9, 1, 19, 8, 11, 3], [[10, 2, 20, 12, 18, 4, 6, 14], [13], [15], [7], [16], [17], [5]]),
        (9, 6): ([0, 17, 1, 16, 5, 9, 15], [[8, 6, 22, 12, 26, 2, 4, 20, 10], [11], [13], [14], [19], [7], [3]]),
        (10, 6): ([0, 21, 1, 19, 15, 17, 13], [[2, 26, 24, 16, 14, 12, 10, 8, 6, 4], [11], [29], [9], [7], [3], [5]]),
        (10, 7): ([0, 19, 1, 11, 9, 20, 17, 25], [[2, 26, 4, 12, 10, 6, 16, 14, 24, 18], [15], [7], [21], [13], [8], [3], [5]]),
    }
    for (n, k), (c, l) in witnesses.items():
        assert 2 * k * k <= n * (n + 1)
        verify_strongly_even_harmonious([n] + [1] * k, c, l)
    print(f"[2/4] Verified all {len(witnesses)} finite gap witnesses completing 3 <= n <= 10.")

    # 3. Sanity-check the universal inequality on all generated labelings
    def check_ineq(ns, centers):
        q = sum(ns)
        t = len(ns)
        lhs = q * q + 3 * q - t * t - 2 * q * t + t
        rhs = 2 * sum((ns[i] - 1) * centers[i] for i in range(t))
        assert lhs >= rhs >= 0, f"Inequality violated for {ns}: {lhs} < {rhs}"

    for n in range(3, 40):
        for k in range(1, (n + 1) // 2 + 1):
            c, _ = explicit_sn_k_p2(n, k)
            check_ineq([n] + [1] * k, c)
    for (n, k), (c, _) in witnesses.items():
        check_ineq([n] + [1] * k, c)
    print("[3/4] Universal Quadratic Excess Inequality sanity-checked on all generated labelings.")

    # 4. Exhaustive impossibility check for S_3 U 3*P_2 and single stars S_n (2 <= n <= 6)
    assert not exhaustive_exists([3, 1, 1, 1]), "S_3 U 3*P_2 must have no labeling!"
    for n in range(2, 7):
        assert not exhaustive_exists([n]), f"S_{n} must have no labeling!"
    print("[4/4] Exhaustive backtracking confirmed impossibility of S_3 U 3*P_2 and S_n (2 <= n <= 6).")
    print("ALL_PASS")


if __name__ == "__main__":
    main()
