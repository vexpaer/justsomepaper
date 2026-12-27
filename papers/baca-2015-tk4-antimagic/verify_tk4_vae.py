#!/usr/bin/env python3
"""
Reproducible computational verification for Conjecture 21 of Baca, Semanicova-Fenovcikova,
Wang, and Zhang (J. Appl. Math., 2015, Art. ID 320616):
  tK_4 admits an (a, 1)-vertex-antimagic edge labeling iff t >= 2 (with a = 7t + 2),
  equivalently an E-super vertex-magic total labeling with magic constant k = 17t + 2 iff t >= 2.
"""

import itertools
import sys


def vertex_weights(edges):
    """Given 6-tuple (e0, e1, e2, e3, e4, e5) for K_4, return its 4 vertex weights."""
    e0, e1, e2, e3, e4, e5 = edges
    return (
        e0 + e2 + e4,
        e0 + e3 + e5,
        e1 + e2 + e5,
        e1 + e3 + e4,
    )


def verify_t1_impossible():
    """Exhaustively check all 6! = 720 bijections for t = 1."""
    count = 0
    for perm in itertools.permutations(range(1, 7)):
        count += 1
        ws = sorted(vertex_weights(perm))
        if len(set(ws)) == 4 and ws == [ws[0], ws[0] + 1, ws[0] + 2, ws[0] + 3]:
            raise AssertionError(f"Unexpected (a,1)-VAE labeling for t=1: {perm}, weights={ws}")
    assert count == 720
    return count


def even_edges(m, i):
    """Closed-form edge labels for t = 2m (m >= 1), copy 0 <= i < 2m."""
    if i < m:
        return (i + 1, m + 1 + i, 10 * m + 1 + i, 8 * m + 1 + i, 10 * m - i, 7 * m - i)
    j = i - m
    return (2 * m + 1 + j, 5 * m + 1 + j, 4 * m + 1 + j, 3 * m + 1 + j, 8 * m - j, 12 * m - j)


def t3_edges(i):
    """Explicit witness for t = 3."""
    return (
        (12, 18, 10, 13, 3, 1),
        (2, 7, 6, 9, 16, 17),
        (4, 11, 5, 8, 14, 15),
    )[i]


def odd_ge5_edges(m, i):
    """Closed-form edge labels for t = 2m + 3 (m >= 1), copy 0 <= i < 2m + 3."""
    if i < m:
        return (2 + i, m + 2 + i, 9 * m + 14 + i, 11 * m + 18 + i, 9 * m + 13 - i, 5 * m + 7 - i)
    if i < 2 * m:
        j = i - m
        return (7 * m + 12 + j, 5 * m + 8 + j, 6 * m + 12 + j, 10 * m + 18 + j, 4 * m + 3 - j, 3 * m + 3 - j)
    if i == 2 * m:
        return (1, 4 * m + 7, 4 * m + 4, 6 * m + 8, 12 * m + 18, 10 * m + 17)
    if i == 2 * m + 1:
        return (4 * m + 5, 2 * m + 2, 6 * m + 11, 8 * m + 13, 10 * m + 16, 8 * m + 12)
    return (10 * m + 15, 10 * m + 14, 6 * m + 10, 4 * m + 6, 6 * m + 9, 2 * m + 3)


def construct_labeling(t):
    assert t >= 2
    if t % 2 == 0:
        m = t // 2
        return [even_edges(m, i) for i in range(t)]
    if t == 3:
        return [t3_edges(i) for i in range(3)]
    m = (t - 3) // 2
    return [odd_ge5_edges(m, i) for i in range(t)]


def verify_instance(t):
    copies = construct_labeling(t)
    edge_labels = [e for c in copies for e in c]
    weights = [w for c in copies for w in vertex_weights(c)]

    expected_edges = list(range(1, 6 * t + 1))
    a = 7 * t + 2
    expected_weights = list(range(a, a + 4 * t))

    assert len(edge_labels) == 6 * t
    assert sorted(edge_labels) == expected_edges, f"Edge bijection failed at t={t}"
    assert len(weights) == 4 * t
    assert sorted(weights) == expected_weights, f"Weight bijection failed at t={t}"

    # Verify E-SVMT duality: k = 17t + 2, vertex label v(u) = k - w(u) in {6t+1, ..., 10t}
    k = 17 * t + 2
    vertex_labels = [k - w for w in weights]
    assert sorted(vertex_labels) == list(range(6 * t + 1, 10 * t + 1)), f"E-SVMT vertex bijection failed at t={t}"
    assert sorted(edge_labels + vertex_labels) == list(range(1, 10 * t + 1)), f"E-SVMT total bijection failed at t={t}"
    assert all(w + v == k for w, v in zip(weights, vertex_labels))


def main():
    max_t = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    perms_checked = verify_t1_impossible()
    for t in range(2, max_t + 1):
        verify_instance(t)
    print(f"CHECK 1 (t=1 impossibility): PASS ({perms_checked}/720 permutations rejected)")
    print(f"CHECK 2 (t=2..{max_t} (a,1)-VAE edge & weight bijections, a=7t+2): PASS ({max_t - 1}/{max_t - 1} instances)")
    print(f"CHECK 3 (t=2..{max_t} E-SVMT duality, k=17t+2): PASS ({max_t - 1}/{max_t - 1} instances)")
    print("ALL_PASS")


if __name__ == "__main__":
    main()
