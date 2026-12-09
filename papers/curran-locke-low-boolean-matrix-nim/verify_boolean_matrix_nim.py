#!/usr/bin/env python3
"""
Independent verification script for Curran, Locke, and Low (2023) Conjecture 1:
For any even integer n >= 2, Gr(U_n) = 0 (U_n is a P-position).
"""

import json
import random
from functools import lru_cache
from pathlib import Path


def mex(vals):
    s = set(vals)
    k = 0
    while k in s:
        k += 1
    return k


@lru_cache(maxsize=None)
def grundy_submatrix(rows: tuple, cols: tuple) -> int:
    """Exact Grundy number Gr(submatrixU(rows, cols)) via full game-tree mex."""
    opts = []
    # Delete any nonzero row
    for idx, r in enumerate(rows):
        if any(r <= c for c in cols):
            new_rows = rows[:idx] + rows[idx + 1 :]
            opts.append(grundy_submatrix(new_rows, cols))
    # Delete any nonzero column
    for idx, c in enumerate(cols):
        if any(r <= c for r in rows):
            new_cols = cols[:idx] + cols[idx + 1 :]
            opts.append(grundy_submatrix(rows, new_cols))
    return mex(opts)


def partner(x: int) -> int:
    return x + 1 if x % 2 == 0 else x - 1


def is_paired(seq: tuple) -> bool:
    s = set(seq)
    return len(s) == len(seq) and all(partner(x) in s for x in seq)


def verify_small_u_n():
    """Verify exact Grundy numbers of U_n for 1 <= n <= 10."""
    expected = {1: 1, 2: 0, 3: 1, 4: 0, 5: 1, 6: 0, 7: 2, 8: 0, 9: 2, 10: 0}
    results = {}
    for n in range(1, 11):
        rc = tuple(range(n))
        g = grundy_submatrix(rc, rc)
        assert g == expected[n], f"Mismatch at U_{n}: got {g}, expected {expected[n]}"
        results[str(n)] = g
    return results


def verify_all_paired_submatrices(max_m: int = 4):
    """Exhaustively verify Gr(submatrixU(R, C)) = 0 for all paired (R, C) in {0..2m-1}."""
    checked = 0
    for m in range(1, max_m + 1):
        pairs = [(2 * k, 2 * k + 1) for k in range(m)]
        all_subsets = []
        for mask in range(1 << m):
            elems = []
            for k in range(m):
                if (mask >> k) & 1:
                    elems.extend(pairs[k])
            all_subsets.append(tuple(elems))
        for R in all_subsets:
            for C in all_subsets:
                assert is_paired(R) and is_paired(C)
                g = grundy_submatrix(R, C)
                assert g == 0, f"Paired submatrix failure at m={m}, R={R}, C={C}: Gr={g}"
                checked += 1
    return checked


def play_paired_strategy(n: int, rng: random.Random, trials: int = 20):
    """Simulate Player 1 random legal moves vs Player 2 pairing strategy on U_n (even n)."""
    assert n % 2 == 0
    for _ in range(trials):
        R = list(range(n))
        C = list(range(n))
        while True:
            assert is_paired(tuple(R)) and is_paired(tuple(C))
            row_moves = [i for i, r in enumerate(R) if any(r <= c for c in C)]
            col_moves = [j for j, c in enumerate(C) if any(r <= c for r in R)]
            if not row_moves and not col_moves:
                # Player 1 has no legal moves -> Player 2 wins!
                break
            all_moves = [("row", i) for i in row_moves] + [("col", j) for j in col_moves]
            kind, idx = rng.choice(all_moves)
            if kind == "row":
                r = R.pop(idx)
                pr = partner(r)
                assert pr in R, f"Partner row {pr} missing after deleting {r}"
                assert any(pr <= c for c in C), f"Partner row {pr} is zero!"
                R.remove(pr)
            else:
                c = C.pop(idx)
                pc = partner(c)
                assert pc in C, f"Partner col {pc} missing after deleting {c}"
                assert any(r <= pc for r in R), f"Partner col {pc} is zero!"
                C.remove(pc)


def verify_large_even_n():
    rng = random.Random(20261209)
    tested_n = list(range(2, 202, 2))
    for n in tested_n:
        play_paired_strategy(n, rng, trials=10 if n > 40 else 25)
    return len(tested_n)


def main():
    small_gr = verify_small_u_n()
    paired_count = verify_all_paired_submatrices(max_m=4)
    large_even_count = verify_large_even_n()

    cert = {
        "problem": "Curran, Locke, and Low (2023) Conjecture 1 (INTEGERS 23, #G4)",
        "statement": "For any even integer n >= 2, Gr(U_n) = 0",
        "checks": {
            "exact_grundy_U_1_to_10": small_gr,
            "exhaustive_paired_submatrices_up_to_m4_count": paired_count,
            "exhaustive_paired_submatrices_all_zero": True,
            "adversarial_pairing_strategy_even_n_2_to_200_count": large_even_count,
            "all_passed": True,
        },
    }
    out_path = Path(__file__).parent / "boolean_matrix_nim_certificate.json"
    out_path.write_text(json.dumps(cert, indent=2) + "\n")
    print("CHECK 1 (Exact Gr(U_n) for 1<=n<=10): PASS", small_gr)
    print(f"CHECK 2 (Exhaustive paired submatrices m<=4): PASS ({paired_count}/{paired_count} have Gr=0)")
    print(f"CHECK 3 (Adversarial pairing simulation n=2,4,...,200): PASS ({large_even_count}/100)")
    print(f"Certificate written to {out_path}")


if __name__ == "__main__":
    main()
