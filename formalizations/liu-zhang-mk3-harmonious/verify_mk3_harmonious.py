#!/usr/bin/env python3
"""
Independent zero-dependency verification script for Round 112:
the parity characterization of harmonious labelings of mK_3.
"""
import itertools


def edges_mK3(m: int):
    edges = []
    for i in range(m):
        a, b, c = 3 * i, 3 * i + 1, 3 * i + 2
        edges.extend([(a, b), (a, c), (b, c)])
    return edges


def edges_cycle(n: int):
    return [(i, (i + 1) % n) for i in range(n)]


def is_harmonious(n: int, edges) -> bool:
    q = len(edges)
    assert q == n, "Expected q = p = n"
    for perm in itertools.permutations(range(n)):
        edge_sums = {(perm[u] + perm[v]) % q for (u, v) in edges}
        if len(edge_sums) == q:
            return True
    return False


def liu_zhang_val(k: int, v: int) -> int:
    i, r = divmod(v, 3)
    if r == 0:
        return i
    elif r == 1:
        return (4 * k - 2 * i) if i < k else (6 * k + 1 - 2 * i)
    else:
        return (5 * k + 3 + i) if i < k else (3 * k + 2 + i)


def main():
    # These are all simple 2-regular graph isomorphism types of orders 4 and 6.
    assert not is_harmonious(4, edges_cycle(4)), "C_4 must not be harmonious"
    assert not is_harmonious(6, edges_cycle(6)), "C_6 must not be harmonious"
    assert not is_harmonious(6, edges_mK3(2)), "2K_3 must not be harmonious"
    print("[PASS] Exhaustive permutation search: C_4, C_6, 2K_3 have 0 harmonious labelings.")

    # Modular-sum obstruction for all even n in [2, 6000] and even m in [2, 2000].
    for n in range(2, 6002, 2):
        lhs = 0  # 2 * sum_{v=0}^{n-1} v = n(n-1) == 0 mod n
        rhs = (n * (n - 1) // 2) % n
        assert rhs == n // 2 and rhs != lhs, f"Modular obstruction failed at n={n}"
    for m in range(2, 2002, 2):
        n = 3 * m
        assert (n * (n - 1) // 2) % n == n // 2 != 0
    print("[PASS] Modular-sum obstruction verified for all even n <= 6000 and even m <= 2000.")

    # Liu-Zhang's explicit labeling for all odd m = 2k+1 in [1, 2001].
    for k in range(0, 1001):
        m = 2 * k + 1
        n = 3 * m
        labels = [liu_zhang_val(k, v) for v in range(n)]
        assert set(labels) == set(range(n)), f"Vertex bijection failed at m={m}"
        raw_sums = [labels[u] + labels[v] for (u, v) in edges_mK3(m)]
        assert min(raw_sums) == 3 * k + 1 and max(raw_sums) == 9 * k + 3
        assert len(set(raw_sums)) == n
        mod_sums = {s % n for s in raw_sums}
        assert mod_sums == set(range(n)), f"Edge sum bijection failed at m={m}"
    print("[PASS] Liu-Zhang explicit labeling verified for all odd 1 <= m <= 2001.")

    print("ALL_PASSED")


if __name__ == "__main__":
    main()
