#!/usr/bin/env python3
"""
Zero-dependency Python 3 verifier for E-super vertex-magic total (E-SVMT)
labelings of cubic Harary graphs H_{3,4m}. The general construction settles
the single-Mobius-ladder problem in Zhang-Wang (2015), Conjecture 5.1.
Wang (2025), Conjecture 1, concerns t disjoint copies and is not claimed here.
"""

import itertools
import sys


def verify_k4_impossibility() -> None:
    """Exhaustively verify that H_{3,4} = K_4 admits no E-SVMT labeling."""
    # Edges of K_4: (0,1), (0,2), (0,3), (1,2), (1,3), (2,3)
    for perm in itertools.permutations(range(1, 7)):
        e01, e02, e03, e12, e13, e23 = perm
        s0 = e01 + e02 + e03
        s1 = e01 + e12 + e13
        s2 = e02 + e12 + e23
        s3 = e03 + e13 + e23
        sums = sorted([s0, s1, s2, s3])
        if sums == [sums[0], sums[0] + 1, sums[0] + 2, sums[0] + 3]:
            raise AssertionError(f"Unexpected E-SVMT for K_4: {perm}")
    print("[PASS] K_4 = H_{3,4} impossibility verified exhaustively (0/720 permutations).")


def rim_label(m: int, i: int) -> int:
    """Closed-form label for rim edge e_i = {i, (i+1) mod 4m}, 0 <= i < 4m."""
    if i % 2 == 1:
        return 4 * m + 1 + (i // 2)
    if i < 2 * m:
        return m - (i // 2)
    if i == 2 * m:
        return 3 * m
    return 2 * m - ((i - 2 * m) // 2)


def rung_label(m: int, i: int) -> int:
    """Closed-form label for rung edge d_i = {i, i+2m}, 0 <= i < 2m."""
    if i == 0:
        return 2 * m
    if i == 2 * m - 1:
        return 4 * m
    if i % 2 == 0:
        return 3 * m + (i // 2)
    return 3 * m - 1 - (i // 2)


def closed_form_vertex_edge_sum(m: int, i: int) -> int:
    """Explicit 9-case closed form for S(i) = e_{(i-1) mod 4m} + e_i + d_{i mod 2m}."""
    if i == 0:
        return 9 * m
    if i < 2 * m - 1:
        if i % 2 == 0:
            return 8 * m + (i // 2)
        return 8 * m - (i // 2)
    if i == 2 * m - 1:
        return 9 * m + 1
    if i == 2 * m:
        return 10 * m
    if i == 2 * m + 1:
        return 11 * m
    if i < 4 * m - 1:
        j = (i - 2 * m) // 2
        if i % 2 == 0:
            return 10 * m + j
        return 10 * m - j
    return 11 * m + 1


def verify_h3_4m(m: int) -> None:
    """Verify the closed-form E-SVMT labeling for H_{3, 4m} (m >= 2)."""
    r = 2 * m
    p = 4 * m
    q = 6 * m
    magic_h = 17 * m + 2

    e = [rim_label(m, i) for i in range(p)]
    d = [rung_label(m, i) for i in range(r)]

    # 1. Edge labels form a bijection onto {1, ..., 6m}
    edge_labels = e + d
    assert len(edge_labels) == q
    assert set(edge_labels) == set(range(1, q + 1)), f"Edge label bijection failed for m={m}"

    # 2. Direct graph vertex edge-sums match closed_form_vertex_edge_sum
    sums = []
    for i in range(p):
        s_direct = e[(i - 1) % p] + e[i] + d[i % r]
        s_closed = closed_form_vertex_edge_sum(m, i)
        assert s_direct == s_closed, f"m={m}, i={i}: {s_direct} != {s_closed}"
        sums.append(s_direct)

    # 3. Vertex edge-sums form a bijection onto {7m+2, ..., 11m+1}
    assert set(sums) == set(range(7 * m + 2, 11 * m + 2)), f"Vertex edge-sum set failed for m={m}"

    # 4. Vertex labels f_V(i) = (17m + 2) - S(i) form a bijection onto {6m+1, ..., 10m}
    v_labels = [magic_h - s for s in sums]
    assert set(v_labels) == set(range(q + 1, q + p + 1)), f"Vertex label bijection failed for m={m}"

    # 5. Total labels form a bijection onto {1, ..., 10m} and every vertex weight equals 17m + 2
    assert set(edge_labels + v_labels) == set(range(1, p + q + 1))
    for i in range(p):
        assert v_labels[i] + sums[i] == magic_h


def main() -> int:
    verify_k4_impossibility()
    max_m = 200
    for m in range(2, max_m + 1):
        verify_h3_4m(m)
    print(f"[PASS] Closed-form E-SVMT verified for all H_{{3,4m}} with 2 <= m <= {max_m} "
          f"(covering all n=8k+4 for 1 <= k <= {(max_m - 1)//2} and all n=8k for 1 <= k <= {max_m//2}).")
    print("ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
