#!/usr/bin/env python3
"""Exact finite checks of the residue-pair count used in the even-k proof.

This checks the combinatorial count only; it is not a proof of the 2-adic
root-valuation lemma or a numerical computation of Disc(h_k).
"""
from itertools import combinations


def count_equal_sum_disjoint_pairs(k: int) -> int:
    assert k >= 4 and k % 2 == 0
    modulus = k + 1
    by_sum: dict[int, list[tuple[int, int]]] = {c: [] for c in range(modulus)}
    for i, j in combinations(range(1, k + 1), 2):
        by_sum[(i + j) % modulus].append((i, j))

    total = 0
    for pairs in by_sum.values():
        for p, q in combinations(pairs, 2):
            assert set(p).isdisjoint(q), (k, p, q)
            total += 1
    return total


def main() -> None:
    for k in range(4, 202, 2):
        observed = count_equal_sum_disjoint_pairs(k)
        expected = k * (k - 2) * (k - 3) // 8
        assert observed == expected, (k, observed, expected)
    print("Residue-pair count verified for every even k from 4 through 200.")


if __name__ == "__main__":
    main()
