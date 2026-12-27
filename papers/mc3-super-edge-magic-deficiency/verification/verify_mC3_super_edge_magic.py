#!/usr/bin/env python3
"""
Zero-dependency Python 3 verification script for:
  "Refutation of the Figueroa-Centeno–Ichishima–Muntaner-Batle Conjecture on
   the Super Edge-Magic Deficiency of Cycle Unions and Complete Characterization of μ_s(m C_3)"

Verifies:
  1. Exhaustive impossibility of 4 C_3 ∪ k K_1 (all 3,600 edge-sum partitions into 4 triangles (1,800 per parity class)
     yield at most 11 < 12 distinct vertex labels).
  2. Exact algebraic variance identity on random and structured triangle labelings for m = 2..40.
  3. Complete closed-form SEMT labeling of (2t+1) C_3 for all t = 0..200 (m = 1, 3, ..., 401).
  4. Explicit SEMT witnesses for 4C_4+K_1, 4C_5+K_1, and 4C_7+K_1.
"""

from itertools import combinations
import random


def verify_semt_cycle_union(cycles, k_isolated, isolated_labels):
    """Verify full SEMT axioms for m cycles (list of vertex-label lists) + k_isolated K_1."""
    m = len(cycles)
    n = len(cycles[0])
    assert all(len(c) == n for c in cycles), "Cycle lengths must match"
    assert len(isolated_labels) == k_isolated
    p = m * n + k_isolated
    q = m * n

    all_v = [lbl for c in cycles for lbl in c] + list(isolated_labels)
    assert len(all_v) == p
    assert set(all_v) == set(range(1, p + 1)), f"Vertex labels not 1..{p}"

    edge_sums = []
    for c in cycles:
        for j in range(n):
            edge_sums.append(c[j] + c[(j + 1) % n])
    assert len(edge_sums) == q
    s = min(edge_sums)
    assert set(edge_sums) == set(range(s, s + q)), f"Edge sums not consecutive: {sorted(edge_sums)}"

    magic_k = p + q + s
    fE = [magic_k - es for es in edge_sums]
    assert set(fE) == set(range(p + 1, p + q + 1))
    assert all(es + fe == magic_k for es, fe in zip(edge_sums, fE))
    return s, magic_k


def test_1_exhaustive_4C3():
    """Exhaustively enumerate all partitions of {0..11} into 4 triples in either parity class."""
    # For a SEMT labeling with edge sums {s, ..., s+11}, subtracting s gives {0, ..., 11}.
    # For each triangle, the sum of its three shifted edge sums has parity s. Thus every
    # triple must have the same parity: even when s is even, odd when s is odd.
    # The doubled shifted vertex labels are a+c-b, a+b-c, b+c-a; distinctness is preserved.
    nums = set(range(12))
    def enumerate_parity(target_parity):
        count = 0
        max_distinct = 0
        def backtrack(remaining, current_triples):
            nonlocal count, max_distinct
            if not remaining:
                count += 1
                verts = []
                for a, b, c in current_triples:
                    verts.extend([a + c - b, a + b - c, b + c - a])
                d = len(set(verts))
                max_distinct = max(max_distinct, d)
                assert d <= 11, f"Unexpected 12 distinct vertices: {current_triples}"
                return
            first = min(remaining)
            rest = sorted(remaining - {first})
            for b, c in combinations(rest, 2):
                if (first + b + c) % 2 == target_parity:
                    backtrack(remaining - {first, b, c}, current_triples + [(first, b, c)])
        backtrack(nums, [])
        return count, max_distinct
    even_count, even_max = enumerate_parity(0)
    odd_count, odd_max = enumerate_parity(1)
    assert even_count == odd_count == 1800, f"Expected 1800 partitions in each parity class, got {even_count} and {odd_count}"
    assert even_max == odd_max == 11, f"Expected max_distinct = 11 in each parity class, got {even_max} and {odd_max}"
    total = even_count + odd_count
    print(f"[PASS] Test 1: Exhaustive 4C_3 check ({total} partitions; {even_count} even-sum and {odd_count} odd-sum; max distinct vertices = 11 < 12)")

def test_2_lagrange_identity():
    """Verify the exact variance decomposition identity for m = 2..40."""
    rng = random.Random(20261213)
    for m in range(2, 41):
        v = [rng.randint(1, 5 * m) for _ in range(3 * m)]
        e = []
        T = []
        for i in range(m):
            a, b, c = v[3 * i], v[3 * i + 1], v[3 * i + 2]
            e.extend([a + b, b + c, c + a])
            T.append(a + b + c)
        lhs = sum((ei - ej) ** 2 for ei in e for ej in e)
        rhs = sum((vi - vj) ** 2 for vi in v for vj in v) + 3 * sum((Ti - Tj) ** 2 for Ti in T for Tj in T)
        assert lhs == rhs
    print("[PASS] Test 2: Exact triangle Lagrange variance identity verified for m = 2..40")


def test_3_odd_mC3_closed_form():
    """Verify the 2-group closed-form SEMT labeling of (2t+1)C_3 for t = 0..200."""
    for t in range(201):
        cycles = []
        for i in range(t + 1):
            cycles.append([1 + i, 3 * t + 2 + i, 6 * t + 3 - 2 * i])
        for j in range(t):
            cycles.append([t + 2 + j, 2 * t + 2 + j, 6 * t + 2 - 2 * j])
        s, k = verify_semt_cycle_union(cycles, 0, [])
        assert s == 3 * t + 3
        assert k == 15 * t + 9
    print("[PASS] Test 3: Closed-form SEMT labeling of (2t+1)C_3 verified for t = 0..200 (m = 1..401 odd)")


def test_4_sharpness_witnesses():
    """Verify explicit SEMT witnesses for n >= 4 with mn ≡ 0 (mod 4)."""
    witnesses = [
        ("4C_4 + K_1", [[1, 11, 3, 17], [2, 13, 12, 14], [15, 8, 16, 6], [7, 10, 9, 4]], [5]),
        ("4C_5 + K_1", [[1, 15, 2, 10, 20], [11, 18, 13, 14, 8], [3, 17, 7, 6, 12], [19, 9, 5, 21, 4]], [16]),
        ("4C_7 + K_1", [
            [1, 19, 22, 17, 11, 23, 21],
            [2, 24, 18, 15, 28, 12, 25],
            [3, 16, 13, 5, 20, 4, 27],
            [6, 26, 10, 7, 14, 9, 29],
        ], [8]),

    ]
    for name, cycles, iso in witnesses:
        s, k = verify_semt_cycle_union(cycles, len(iso), iso)
        m = len(cycles)
        n = len(cycles[0])
        assert (m * n) % 4 == 0
        print(f"       Witness {name}: s = {s}, k = {k}, μ_s = 1 verified")
    print("[PASS] Test 4: All 3 sharpness witnesses (4C_4+K_1, 4C_5+K_1, 4C_7+K_1) verified")


if __name__ == "__main__":
    test_1_exhaustive_4C3()
    test_2_lagrange_identity()
    test_3_odd_mC3_closed_form()
    test_4_sharpness_witnesses()
    print("ALL_PASS")
