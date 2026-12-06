#!/usr/bin/env python3
"""
Independent zero-dependency verifier for Conjecture 4.1 of
Sundarrajan R. & Murugan V., "Gap-vertex labellings of generalized Petersen graphs",
Ars Combinatoria 168 (2026), pp. 123-137 (DOI: 10.61091/ars168-08).

Verifies:
  1. Exhaustive brute-force non-existence of gap-[3]-vertex labellings for P(3, 1) and P(6, 2),
     plus explicit gap-[4] witnesses.
  2. Explicit gap-[2] witness for all bipartite P(n, k) (n even, k odd) with 3 <= n <= 150.
  3. Explicit gap-[3] constructive witnesses for ALL non-bipartite P(n, k) != P(3, 1), P(6, 2)
     with 3 <= n <= 150 and 1 <= k < n/2 (5,550 graphs total).
"""

import itertools
import sys


def verify_labelling(n: int, k: int, q: int, fv: list[int], fu: list[int]) -> bool:
    """Verify a zero-indexed gap-[q]-vertex labelling (values in {0, ..., q-1})."""
    if len(fv) != n or len(fu) != n:
        return False
    if any(x < 0 or x >= q for x in fv) or any(x < 0 or x >= q for x in fu):
        return False
    cv = [
        max(fv[(i - 1) % n], fv[(i + 1) % n], fu[i])
        - min(fv[(i - 1) % n], fv[(i + 1) % n], fu[i])
        for i in range(n)
    ]
    cu = [
        max(fu[(i - k) % n], fu[(i + k) % n], fv[i])
        - min(fu[(i - k) % n], fu[(i + k) % n], fv[i])
        for i in range(n)
    ]
    for i in range(n):
        if cv[i] == cv[(i + 1) % n]:
            return False
        if cv[i] == cu[i]:
            return False
        if cu[i] == cu[(i + k) % n]:
            return False
    return True


def construct_k2(n: int) -> tuple[list[int], list[int]]:
    bulk_v = [0, 1, 2, 0]
    r = n % 4
    if r == 0:
        fv = [bulk_v[i % 4] for i in range(n)]
        fu = [0] * n
    elif r == 1:
        fv = [0, 1, 0, 2, 0] + [bulk_v[(i - 5) % 4] for i in range(5, n)]
        fu = [1 if i == 4 else 0 for i in range(n)]
    elif r == 2:
        fv = [0, 1, 0, 2, 0, 0, 1, 0, 2, 0] + [bulk_v[(i - 10) % 4] for i in range(10, n)]
        fu = [1 if i in (4, 9) else 0 for i in range(n)]
    else:
        fv = [1, 0, 2, 0, 1, 2, 0] + [bulk_v[(i - 7) % 4] for i in range(7, n)]
        fu = [1 if i == 3 else 0 for i in range(n)]
    return fv, fu


def build_from_T_blocks(n: int, blk: list[int]) -> tuple[list[int], list[int]]:
    fv = [blk[i] if i % 2 == 0 else (blk[i] + 1) % 3 for i in range(n)]
    fu = [1 if (i % 2 == 1 and blk[i] == 2 and blk[(i + 1) % n] == 1) else 0 for i in range(n)]
    return fv, fu


def construct_even_even(n: int, k: int) -> tuple[list[int], list[int]]:
    q, r = divmod(n, k)
    if r == 0:
        if q % 2 == 0:
            blk = [0 if (i // k) % 2 == 0 else 2 for i in range(n)]
        else:
            blk = [1 if i // k == q - 1 else (0 if (i // k) % 2 == 0 else 2) for i in range(n)]
        return build_from_T_blocks(n, blk)
    if q % 2 == 0:
        blk = [1 if i // k == q else (0 if (i // k) % 2 == 0 else 2) for i in range(n)]
        return build_from_T_blocks(n, blk)
    if q >= 5:
        def btype(b: int) -> int:
            if b == 0:
                return 0
            if b == 1:
                return 2
            if b == 2 or b == q:
                return 1
            return 0 if b % 2 == 1 else 2
        blk = [btype(i // k) for i in range(n)]
        return build_from_T_blocks(n, blk)
    # q == 3
    if (n, k) == (14, 4):
        return ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0],
                [0, 2, 0, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 0])
    if (n, k) == (22, 6):
        return ([2, 2, 1, 2, 0, 0, 1, 1, 2, 1, 2, 2, 1, 2, 1, 0, 2, 2, 2, 1, 2, 0],
                [1, 2, 2, 1, 2, 1, 2, 2, 1, 0, 1, 0, 2, 0, 0, 1, 2, 2, 0, 2, 0, 2])
    if n == 4 * k - 2:
        lens = [k - 2, k - 2, 2, k - 2, k - 4, 6]
    else:
        m = n // 2
        b, s = divmod(m, 6)
        lens = [
            2 * b + (2 if s >= 1 else 0),
            2 * b + (2 if s >= 3 else 0),
            2 * b + (2 if s >= 5 else 0),
            2 * b + (2 if s >= 2 else 0),
            2 * b + (2 if s >= 4 else 0),
            2 * b,
        ]
    types = [0, 2, 1, 0, 2, 1]
    blk = []
    for t, L in zip(types, lens):
        blk.extend([t] * L)
    return build_from_T_blocks(n, blk)


def construct_odd_even(n: int, k: int) -> tuple[list[int], list[int]]:
    q, r = divmod(n, k)
    if q == 2:
        fv = [0 if i < k else ((1 if i % 2 == 0 else 0) if i < 2 * k else 0) for i in range(n)]
        fu = [(1 if i % 2 == 0 else 2) if i < k else (0 if i < 2 * k else (0 if i % 2 == 0 else 2)) for i in range(n)]
        return fv, fu
    if q % 2 == 1:
        fv = [(2 if i % 2 == 0 else 1) if i >= q * k else (0 if (i // k) % 2 == 0 else (0 if i % 2 == 0 else 2)) for i in range(n)]
        fu = [(0 if i % 2 == 0 else 2) if i >= q * k else ((0 if i % 2 == 0 else 1) if (i // k) % 2 == 0 else (1 if i % 2 == 0 else 0)) for i in range(n)]
        return fv, fu
    if r == 1:
        fv = [2 if i == q * k else (0 if i < k else ((2 if i % 2 == 0 else 1) if i < 2 * k else ((0 if i % 2 == 0 else 2) if (i // k) % 2 == 0 else 0))) for i in range(n)]
        fu = [0 if i == q * k else ((0 if i % 2 == 0 else 1) if i < k else (0 if i < 2 * k else ((1 if i % 2 == 0 else 0) if (i // k) % 2 == 0 else (0 if i % 2 == 0 else 1)))) for i in range(n)]
        return fv, fu
    # q >= 4 even, r >= 3 odd
    fv = [0 if (i >= q * k or i < 2 * k or (i // k) % 2 == 0) else (0 if i % 2 == 0 else 2) for i in range(n)]
    fu = [(0 if i % 2 == 0 else 1) if i >= q * k else ((1 if i == k - 1 else (2 if i % 2 == 0 else 0)) if i < k else ((0 if i % 2 == 0 else 2) if i < 2 * k else ((0 if i % 2 == 0 else 1) if (i // k) % 2 == 0 else (1 if i % 2 == 0 else 0)))) for i in range(n)]
    return fv, fu


def construct_odd_odd(n: int, k: int) -> tuple[list[int], list[int]]:
    if n >= 3 * k:
        fv = [(0 if i % 2 == 0 else 2) if i < k else ((0 if i % 2 == 0 else 1) if i < n - k else (2 if i % 2 == 0 else 1)) for i in range(n)]
        fu = [0] * n
        return fv, fu
    if n == 2 * k + 1:
        # Graph isomorphism P(2k+1, k) ≅ P(2k+1, 2): v'_i = u_{2i}, u'_i = v_{2i}
        fv2, fu2 = construct_k2(n)
        fv = [fu2[(2 * i) % n] for i in range(n)]
        fu = [fv2[(2 * i) % n] for i in range(n)]
        return fv, fu
    r = n - 2 * k
    fv = [(0 if i % 2 == 0 else (2 if (i // r) % 2 == 0 else 0)) if i < k else ((0 if i % 2 == 0 else 2) if i < 2 * k else 0) for i in range(n)]
    fu = [(0 if i % 2 == 0 else (0 if (i // r) % 2 == 0 else 1)) if i < k else (((1 if i % 2 == 0 else 0) if ((i - k) // r) % 2 == 0 else (0 if i % 2 == 0 else 1)) if i < 2 * k else (1 if i % 2 == 0 else 0)) for i in range(n)]
    return fv, fu


def brute_force_no_gap3(n: int, k: int) -> bool:
    """Return True iff NO gap-[3]-vertex labelling exists for P(n, k)."""
    for vals in itertools.product(range(3), repeat=2 * n):
        fv = list(vals[:n])
        fu = list(vals[n:])
        if verify_labelling(n, k, 3, fv, fu):
            return False
    return True


def main() -> int:
    # 1. Exhaustive verification of P(3, 1) and P(6, 2)
    assert brute_force_no_gap3(3, 1), "Unexpected gap-[3] labelling for P(3, 1)"
    assert verify_labelling(3, 1, 4, [0, 0, 1], [1, 3, 0]), "P(3, 1) gap-[4] witness failed"
    assert brute_force_no_gap3(6, 2), "Unexpected gap-[3] labelling for P(6, 2)"
    assert verify_labelling(6, 2, 4, [0, 0, 0, 0, 1, 3], [3, 0, 1, 2, 0, 0]), "P(6, 2) gap-[4] witness failed"
    print("[PASS] Exhaustive non-existence of gap-[3] & gap-[4] witnesses for P(3, 1) and P(6, 2)")

    # 2. All 5,550 generalized Petersen graphs P(n, k) with 3 <= n <= 150, 1 <= k < n/2
    total = 0
    bip_count = 0
    gap3_count = 0
    exc_count = 0
    for n in range(3, 151):
        for k in range(1, (n + 1) // 2):
            total += 1
            if (n, k) in ((3, 1), (6, 2)):
                exc_count += 1
                continue
            if n % 2 == 0 and k % 2 == 1:
                fv = [i % 2 for i in range(n)]
                fu = [1] * n
                assert verify_labelling(n, k, 2, fv, fu), f"Bipartite witness failed for P({n}, {k})"
                bip_count += 1
            else:
                if k == 2:
                    fv, fu = construct_k2(n)
                elif n % 2 == 0:
                    fv, fu = construct_even_even(n, k)
                elif k % 2 == 0:
                    fv, fu = construct_odd_even(n, k)
                else:
                    fv, fu = construct_odd_odd(n, k)
                assert verify_labelling(n, k, 3, fv, fu), f"Gap-[3] witness failed for P({n}, {k})"
                gap3_count += 1

    print(f"[PASS] Verified all {total} generalized Petersen graphs P(n, k) for 3 <= n <= 150:")
    print(f"       - Exceptions (chi_v^g = 4): {exc_count}")
    print(f"       - Bipartite  (chi_v^g = 2): {bip_count}")
    print(f"       - Remaining  (chi_v^g = 3): {gap3_count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
