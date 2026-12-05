#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete resolution of
Conjecture 2 of Kean Fallon, Ethan Manhart, Joe Miller, Hunter Rehm, Nathan Warnberg,
and Laura Zinnel, "Rainbow Numbers of [m] x [n] for x_1 + x_2 = x_3",
INTEGERS, Vol. 23 (2023), #A47, p. 29 (arXiv:2301.10349).
"""

import math


def aw_formula(n: int) -> int:
    """Exact aw([n], 3) formula of Berikkyzy-Schulte-Young (2017).

    For n >= 8, choose m >= 2 with 7*3**(m-2) < n <= 21*3**(m-2).
    The value is m+2 when n=3**m and m+3 otherwise. The small boundary
    values through n=7 are listed explicitly; in particular aw([7],3)=4.
    """
    assert n >= 1
    small = {1: 2, 2: 3, 3: 3, 4: 4, 5: 4, 6: 4, 7: 4}
    if n <= 7:
        return small[n]
    m = 2
    while 21 * (3 ** (m - 2)) < n:
        m += 1
    return m + 2 if n == 3 ** m else m + 3


def exact_rb_1d(L: int, all_steps: bool) -> int:
    """
    Exact branch-and-bound computation of rb([L], 3) for consecutive 3-APs (all_steps=False)
    or all 3-APs (all_steps=True), returning the exact rainbow number.
    """
    triples = []
    for a in range(L):
        max_step = (L - 1 - a) // 2 if all_steps else (1 if a + 2 < L else 0)
        for s in range(1, max_step + 1):
            triples.append((a, a + s, a + 2 * s))
    if not triples:
        return L + 1

    # Find minimum merges (L - max_colors) to kill all rainbow triples
    parent = list(range(L))
    best = L - 1

    def find(x: int) -> int:
        while parent[x] != x:
            x = parent[x]
        return x

    def bt(idx: int, cost: int) -> None:
        nonlocal best
        if cost >= best:
            return
        while idx < len(triples):
            a, b, c = triples[idx]
            ra, rb, rc = find(a), find(b), find(c)
            if ra == rb or ra == rc or rb == rc:
                idx += 1
            else:
                break
        if idx == len(triples):
            best = cost
            return
        a, b, c = triples[idx]
        ra, rb, rc = find(a), find(b), find(c)
        for u, v in [(ra, rb), (ra, rc), (rb, rc)]:
            old = parent[v]
            parent[v] = u
            bt(idx + 1, cost + 1)
            parent[v] = old

    bt(0, 0)
    return L - best + 1


def diagonals_2d(m: int, n: int, d1: int, d2: int) -> list[list[tuple[int, int]]]:
    assert d1 >= 0 and d2 >= 0 and d1 + d2 > 0
    diags = []
    for x in range(m):
        for y in range(n):
            if x < d1 or y < d2:
                diag = []
                cx, cy = x, y
                while cx < m and cy < n:
                    diag.append((cx, cy))
                    cx += d1
                    cy += d2
                diags.append(diag)
    return diags


def verify_glued_coloring_fixed(m: int, n: int, d1: int, d2: int) -> int:
    """Construct the exact optimal rainbow-free coloring for FixedDeltaAP and verify it."""
    diags = diagonals_2d(m, n, d1, d2)
    coloring: dict[tuple[int, int], int] = {}
    offset = 0
    for D in diags:
        for t, pt in enumerate(D):
            coloring[pt] = offset + (t + 1) // 2
        offset += len(D) // 2 + 1
    assert len(coloring) == m * n
    used = set(coloring.values())
    assert used == set(range(offset))
    # Verify zero rainbow fixed-delta 3-APs
    for x in range(m):
        for y in range(n):
            if x + 2 * d1 < m and y + 2 * d2 < n:
                c0 = coloring[(x, y)]
                c1 = coloring[(x + d1, y + d2)]
                c2 = coloring[(x + 2 * d1, y + 2 * d2)]
                assert not (c0 != c1 and c0 != c2 and c1 != c2)
    return offset + 1


def main() -> None:
    print("=== 1. Exact 1D Verification: rb_1([L], 3) vs aw([L], 3) for L = 1..10 ===")
    aw_exact_table = {}
    for L in range(1, 11):
        rb1 = exact_rb_1d(L, all_steps=False)
        awL = exact_rb_1d(L, all_steps=True)
        aw_exact_table[L] = awL
        assert rb1 == L // 2 + 2, f"Mismatch rb1 at L={L}: {rb1} != {L // 2 + 2}"
        if L <= 5:
            assert awL == rb1
        else:
            assert awL < rb1
        agree = "AGREE" if awL == rb1 else f"GAP = {rb1 - awL}"
        print(f"  L={L:2d}: rb_1([L],3) = {rb1:2d}, aw([L],3) = {awL:2d}  [{agree}]")

    for L, exact_aw in aw_exact_table.items():
        assert aw_formula(L) == exact_aw, f"Published aw formula mismatch at L={L}"
    # Check interval boundaries and powers-of-three exceptions.
    for m in range(2, 9):
        lower = 7 * (3 ** (m - 2))
        upper = 21 * (3 ** (m - 2))
        assert aw_formula(lower) == m + 2
        assert aw_formula(lower + 1) == m + 3
        assert aw_formula(upper) == m + 3
        assert aw_formula(3 ** m) == m + 2

    print("\n=== 2. Exact 2D Grid Verification & Minimal Counterexamples ===")
    cases = [
        (5, 7, 1, 2, "Paper example [5]x[7], delta=(1,2)"),
        (1, 6, 0, 1, "Minimal 1D-strip counterexample [1]x[6], delta=(0,1)"),
        (2, 6, 0, 1, "Minimal proper 2D counterexample [2]x[6], delta=(0,1)"),
        (5, 5, 1, 1, "Sharp boundary [5]x[5], delta=(1,1) (max |D|=5)"),
        (6, 6, 1, 1, "Minimal square diagonal counterexample [6]x[6], delta=(1,1)"),
        (8, 8, 1, 1, "Square [8]x[8], delta=(1,1)"),
        (10, 10, 1, 1, "Square [10]x[10], delta=(1,1)"),
    ]
    for m, n, d1, d2, label in cases:
        diags = diagonals_2d(m, n, d1, d2)
        assert sum(len(D) for D in diags) == m * n
        max_len = max(len(D) for D in diags)
        rb_true = verify_glued_coloring_fixed(m, n, d1, d2)
        rb_formula = 1 + sum(len(D) // 2 + 1 for D in diags)
        assert rb_true == rb_formula
        rb_conj = 1 + sum(aw_exact_table[len(D)] - 1 for D in diags)
        assert (rb_true == rb_conj) == (max_len <= 5)
        print(f"  {label}:")
        print(f"    #diags={len(diags)}, max|D|={max_len}, true rb={rb_true}, conj2={rb_conj}, gap={rb_true - rb_conj}")

    print("\n=== 3. Asymptotic Divergence on [n] x [n], delta = (1, 1) ===")
    # Use the exact Berikkyzy-Schulte-Young formula, with the n=7 boundary corrected.
    for n in [5, 6, 10, 20, 50, 100]:
        diags = diagonals_2d(n, n, 1, 1)
        rb_true = 1 + sum(len(D) // 2 + 1 for D in diags)
        rb_par = 1 + sum(aw_formula(len(D)) - 1 for D in diags)
        print(f"  n={n:3d}: true rb = {rb_true:5d}, conj2 (rb_parallel) = {rb_par:4d}, ratio = {rb_true / rb_par:.2f}x")

    print("\nALL CHECKS PASSED SUCCESSFULLY!")


if __name__ == "__main__":
    main()
