#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the Javaid-Ismail-Salman-Ahmad-Slamin (2013)
chordal ring antimagic conjecture:
  For every n = 4m >= 8 (m >= 2) and every odd Delta with 3 <= Delta <= n - 3,
  CR_n(1, Delta, n - 1) admits a ((7n + 8)/4, 1)-antimagic labeling.

Verifies:
  1. Closed-form partition (P1, P2, P3) of {1, ..., 2m} for all 2 <= m <= 35, 1 <= d <= m - 1.
  2. Direct graph construction of CR_{4m}(1, Delta, 4m - 1) (6m distinct simple edges,
     edge labels biject onto {1, ..., 6m}, vertex weights biject onto {7m+2, ..., 11m+1})
     for all 2 <= m <= 25 and all odd 3 <= Delta <= 4m - 3 (600 instances).
  3. Explicit certificate printout for (n=8, Delta=3), (n=12, Delta=5), (n=16, Delta=7).
"""

def in_P1(m: int, s: int, y: int) -> bool:
    t = m % s
    if y <= 2 * t:
        return t < y
    return ((2 * m - y) // s) % 2 == 0

def in_P3(m: int, s: int, y: int) -> bool:
    return s < y and in_P1(m, s, y - s)

def in_P2(m: int, s: int, y: int) -> bool:
    return (not in_P1(m, s, y)) and (not in_P3(m, s, y))

def build_partition(m: int, d: int):
    s = d + 1
    assert 2 <= s <= m
    P1 = [y for y in range(1, 2 * m + 1) if in_P1(m, s, y)]
    P2 = [y for y in range(1, 2 * m + 1) if in_P2(m, s, y)]
    P3 = [y for y in range(1, 2 * m + 1) if in_P3(m, s, y)]
    assert len(P1) == m, f"|P1|={len(P1)} != {m}"
    assert len(P2) == s, f"|P2|={len(P2)} != {s}"
    assert len(P3) == m - s, f"|P3|={len(P3)} != {m - s}"
    assert sorted(P1 + P2 + P3) == list(range(1, 2 * m + 1))
    return P1, P2, P3

def construct_labeling(m: int, delta: int):
    n = 4 * m
    assert m >= 2 and delta % 2 == 1 and 3 <= delta <= n - 3
    if delta <= 2 * m - 1:
        d = (delta - 1) // 2
        P1, P2, P3 = build_partition(m, d)
        y_map = {}
        for j in range(2 * m):
            if j < m:
                y_map[j] = P1[j]
            elif j < m + d:
                y_map[j] = P2[j - m]
            elif j == 2 * m - 1:
                y_map[j] = P2[d]
            else:
                y_map[j] = P3[j - (m + d)]
        labels = {}
        for j in range(2 * m):
            labels[("+", j)] = 2 * m + y_map[j]
            labels[("-", j)] = 6 * m - j
            labels[("c", j)] = ((j + m) % (2 * m)) + 1
        return labels
    else:
        sub = construct_labeling(m, n - delta)
        labels = {}
        for j in range(2 * m):
            jp = (-j) % (2 * m)
            labels[("+", j)] = sub[("-", jp)]
            labels[("-", j)] = sub[("+", jp)]
            labels[("c", j)] = sub[("c", jp)]
        return labels

def verify_graph_instance(m: int, delta: int):
    n = 4 * m
    labels = construct_labeling(m, delta)
    edges = {}
    for j in range(2 * m):
        u = 2 * j
        for kind, offset in [("+", 1), ("-", n - 1), ("c", delta)]:
            w = (u + offset) % n
            assert u != w
            e = frozenset((u, w))
            assert e not in edges, f"Duplicate edge {e} at m={m}, delta={delta}"
            edges[e] = labels[(kind, j)]
    assert len(edges) == 6 * m
    assert sorted(edges.values()) == list(range(1, 6 * m + 1))

    weights = [0] * n
    for e, lbl in edges.items():
        for v in e:
            weights[v] += lbl
    expected_weights = list(range(7 * m + 2, 11 * m + 2))
    assert sorted(weights) == expected_weights
    return weights

def main():
    # Test 1: Partition theorem for 2 <= m <= 35, 1 <= d <= m - 1
    part_count = 0
    for m in range(2, 36):
        for d in range(1, m):
            build_partition(m, d)
            part_count += 1
    print(f"[PASS] Test 1: Partition (P1, P2, P3) verified for {part_count} pairs (2 <= m <= 35).")

    # Test 2: Full graph verification for 2 <= m <= 25, all odd 3 <= Delta <= 4m - 3
    graph_count = 0
    for m in range(2, 26):
        for delta in range(3, 4 * m - 2, 2):
            verify_graph_instance(m, delta)
            graph_count += 1
    print(f"[PASS] Test 2: Full CR_n(1, Delta, n-1) antimagic labeling verified for {graph_count} instances (2 <= m <= 25).")

    # Test 3: Sample certificates
    for m, delta in [(2, 3), (3, 5), (4, 7)]:
        w = verify_graph_instance(m, delta)
        print(f"[PASS] Certificate (n={4*m}, Delta={delta}): weights={w}, sorted={sorted(w)}")

    print("ALL_PASS")

if __name__ == "__main__":
    main()
