#!/usr/bin/env python3
"""
Independent verifier for Round 118: Refutation of Ichishima & Oshima (2011) [1515]
Conjecture: mu_s(m * K_{s,t}) = m(st - s - t) + 1 for s, t >= 2.
"""

from itertools import combinations, permutations


def verify_total_sem(num_vertices, edges, fV, label_name):
    """
    Verify the exact Enomoto-Llado-Nakamigawa-Ringel / Ichishima-Oshima
    total-labeling definition of Super Edge-Magic (SEM) graph:
      f : V U E -> {1, ..., p+q} bijection with f(V) = {1, ..., p}
      and f(u) + f(uv) + f(v) = c constant for all uv in E.
    """
    p = num_vertices
    q = len(edges)
    assert len(fV) == p, f"{label_name}: |fV|={len(fV)} != p={p}"
    v_vals = list(fV.values())
    assert sorted(v_vals) == list(range(1, p + 1)), f"{label_name}: f(V) != {{1..{p}}}"

    sums = [fV[u] + fV[v] for (u, v) in edges]
    a = min(sums)
    assert sorted(sums) == list(range(a, a + q)), (
        f"{label_name}: edge sums not {q} consecutive integers: {sorted(sums)}"
    )

    c = p + a + q
    fE = {e: c - (fV[e[0]] + fV[e[1]]) for e in edges}
    e_vals = list(fE.values())
    assert sorted(e_vals) == list(range(p + 1, p + q + 1)), (
        f"{label_name}: f(E) != {{{p+1}..{p+q}}}"
    )

    all_vals = v_vals + e_vals
    assert sorted(all_vals) == list(range(1, p + q + 1)), (
        f"{label_name}: f(V U E) != {{1..{p+q}}}"
    )
    for e in edges:
        assert fV[e[0]] + fE[e] + fV[e[1]] == c
    return c, a


def build_mKst_edges(m, s, t):
    """Vertices of m K_{s,t} are ('A', i, a) and ('B', i, b)."""
    edges = []
    for i in range(m):
        for a in range(s):
            for b in range(t):
                edges.append((("A", i, a), ("B", i, b)))
    return edges


def check_family1_3K2t(t):
    """
    Family 1: 3 K_{2,t} for all t >= 3.
    p = 6t - 2, k = 3t - 8 < 3t - 5 = conj(3, 2, t).
    """
    assert t >= 3
    p = 6 * t - 2
    k = 3 * t - 8
    edges = build_mKst_edges(3, 2, t)
    fV = {}
    # Component 0: A_1 = {2, 2t+2}, B_1 = {4t + 2j : 0 <= j < t}
    fV[("A", 0, 0)] = 2
    fV[("A", 0, 1)] = 2 * t + 2
    for j in range(t):
        fV[("B", 0, j)] = 4 * t + 2 * j
    # Component 1: A_2 = {2t, 2t+1}, B_2 = {2j + 1 : 0 <= j < t}
    fV[("A", 1, 0)] = 2 * t
    fV[("A", 1, 1)] = 2 * t + 1
    for j in range(t):
        fV[("B", 1, j)] = 2 * j + 1
    # Component 2: A_3 = {2t-2, 4t-2}, B_3 = {2t + 3 + 2j : 0 <= j < t}
    fV[("A", 2, 0)] = 2 * t - 2
    fV[("A", 2, 1)] = 4 * t - 2
    for j in range(t):
        fV[("B", 2, j)] = 2 * t + 3 + 2 * j

    used = set(fV.values())
    assert len(used) == 3 * (2 + t)
    iso = sorted(set(range(1, p + 1)) - used)
    assert len(iso) == k
    for idx, val in enumerate(iso):
        fV[("I", idx)] = val

    c, a = verify_total_sem(p, edges, fV, f"3K_{{2,{t}}}")
    assert a == 2 * t + 1
    conj_k = 3 * (2 * t - 2 - t) + 1
    assert k < conj_k, f"Expected {k} < {conj_k}"


def check_family2_2K2_2r(r):
    """
    Family 2: 2 K_{2, 2r} for all r >= 2.
    p = max(14, 8r - 3), k = p - 2(2 + 2r) < 4r - 3 = conj(2, 2, 2r).
    """
    assert r >= 2
    p = max(14, 8 * r - 3)
    k = p - 2 * (2 + 2 * r)
    edges = build_mKst_edges(2, 2, 2 * r)
    fV = {}
    # Component 0: A_1 = {12, 14}, B_1 = U_{j=0}^{r-1} {8j+1, 8j+2}
    fV[("A", 0, 0)] = 12
    fV[("A", 0, 1)] = 14
    for j in range(r):
        fV[("B", 0, 2 * j)] = 8 * j + 1
        fV[("B", 0, 2 * j + 1)] = 8 * j + 2
    # Component 1: A_2 = {6, 7}, B_2 = U_{j=0}^{r-1} {8j+3, 8j+5}
    fV[("A", 1, 0)] = 6
    fV[("A", 1, 1)] = 7
    for j in range(r):
        fV[("B", 1, 2 * j)] = 8 * j + 3
        fV[("B", 1, 2 * j + 1)] = 8 * j + 5

    used = set(fV.values())
    assert len(used) == 2 * (2 + 2 * r)
    iso = sorted(set(range(1, p + 1)) - used)
    assert len(iso) == k
    for idx, val in enumerate(iso):
        fV[("I", idx)] = val

    c, a = verify_total_sem(p, edges, fV, f"2K_{{2,{2*r}}}")
    assert a == 9
    conj_k = 2 * (2 * (2 * r) - 2 - 2 * r) + 1
    assert k < conj_k, f"Expected {k} < {conj_k}"


def check_mK22_parity(max_m=200):
    """
    Verify parity obstruction for m K_{2,2} with k = 0:
      2 * (4m(4m+1)/2) + 4m(4m) + 4m(4m+1)/2 = 40m^2 + 6m != 0 (mod 4m).
    """
    for m in range(1, max_m + 1):
        p = 4 * m
        q = 4 * m
        lhs = 2 * (p * (p + 1) // 2) + (q * p + q * (q + 1) // 2)
        assert lhs == 40 * m * m + 6 * m
        assert lhs % (4 * m) == 2 * m != 0


def check_small_Kst_m1():
    """
    Exhaustive check for m=1 small cases (2,2), (2,3), (2,4), (3,3):
    verify that no SEM labeling exists with p < st + 1.
    """
    for s, t in [(2, 2), (2, 3), (2, 4), (3, 3)]:
        p_target = s * t + 1
        # Check p < p_target has no SEM labeling
        for p in range(s + t, p_target):
            found = False
            for A in combinations(range(1, p + 1), s):
                rem = [x for x in range(1, p + 1) if x not in A]
                for B in combinations(rem, t):
                    sums = [a + b for a in A for b in B]
                    if len(set(sums)) == s * t and max(sums) - min(sums) == s * t - 1:
                        found = True
                        break
                if found:
                    break
            assert not found, f"Unexpected SEM for K_{{{s},{t}}} at p={p}"


def main():
    print("1. Checking minimal counterexample 3 K_{2,3} U K_1 (p=16 < 19)...")
    check_family1_3K2t(3)

    print("2. Checking Infinite Family 1: 3 K_{2,t} for 3 <= t <= 100...")
    for t in range(3, 101):
        check_family1_3K2t(t)

    print("3. Checking Infinite Family 2: 2 K_{2,2r} for 2 <= r <= 100...")
    for r in range(2, 101):
        check_family2_2K2_2r(r)

    print("4. Checking m K_{2,2} (k=0) parity obstruction for 1 <= m <= 200...")
    check_mK22_parity(200)

    print("5. Checking m=1 exhaustive lower bound for K_{2,2}, K_{2,3}, K_{2,4}, K_{3,3}...")
    check_small_Kst_m1()

    print("ALL_PASS")


if __name__ == "__main__":
    main()
