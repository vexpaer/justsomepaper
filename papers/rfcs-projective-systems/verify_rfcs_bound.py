#!/usr/bin/env python3
"""Independent computational verification for the resolution of Conjecture 1 / Problem 5.1
of Li, Li, and Luo (arXiv:2610.42006v1), "Extremal character spectra of finite projective systems".

What this script verifies:
1. Exactness and sharpness of the Boosted Covering Bound F(d, a) = (2^d - 1)(a + 2):
   - Verifies that the dyadic basis construction w_j = 2^(j-1) * (a + 2) (j = 1, ..., d)
     in F_2^d covers {0, 1, ..., (2^d - 1)(a + 2) - 1} via proper subspaces W < F_2^d
     with boosted intervals [mu(W), mu(W) + (d - dim W) + a], for all 0 <= d <= 5 and 0 <= a <= 3.
   - Exhaustively checks all multisets of total weight N = (2^d - 1)(a + 2) + 1 supported on
     PG(d - 1, 2) for (d, a) in {(1, 0), (1, 1), (2, 0), (2, 1)} to confirm none can cover
     {0, 1, ..., N - 1} (directly confirming sharpness beyond the theoretical proof).
2. Sufficiency construction (binary-splitting basis weights):
   - Constructs the coordinate-basis projective [n, k] system M over F_q for every
     1 <= r <= k <= n with n - r + 1 < 2^(k - r + 1).
   - Explicitly enumerates ALL (k - r)-dimensional subspaces of F_q^k and verifies that
     Sigma_r(M) == {0, 1, ..., n - r} for:
       * q = 2, all 1 <= r <= k <= 5 and all k <= n <= 2^(k - r + 1) + r - 2;
       * q = 3, all 1 <= r <= k <= 4 and all k <= n <= 2^(k - r + 1) + r - 2.
3. Hyperplane-lifting and induction step spot-check:
   - For all multisets of weight N = 7 on PG(1, 2) (the d = 2, a = 0 boundary corresponding
     to (k, r, n) = (4, 2, 9) and (5, 3, 10)), confirms that no multiset satisfies the
     (d = 2, a = 0)-covering condition.
"""

from __future__ import annotations

import itertools
import json
import sys
from typing import Dict, List, Sequence, Set, Tuple


def proj_points(d: int, q: int) -> List[Tuple[int, ...]]:
    """Return canonical representatives (first nonzero entry = 1) of PG(d - 1, q)."""
    pts: List[Tuple[int, ...]] = []
    for vec in itertools.product(range(q), repeat=d):
        for entry in vec:
            if entry != 0:
                if entry == 1:
                    pts.append(vec)
                break
    return pts


def rref_subspaces(k: int, dim: int, q: int) -> List[Tuple[Tuple[int, ...], ...]]:
    """Enumerate all `dim`-dimensional subspaces of F_q^k via reduced row echelon form."""
    if dim == 0:
        return [()]
    subspaces: List[Tuple[Tuple[int, ...], ...]] = []
    for pivots in itertools.combinations(range(k), dim):
        free_positions: List[Tuple[int, int]] = []
        for row_idx, pcol in enumerate(pivots):
            for col in range(pcol + 1, k):
                if col not in pivots:
                    free_positions.append((row_idx, col))
        for vals in itertools.product(range(q), repeat=len(free_positions)):
            mat = [[0] * k for _ in range(dim)]
            for row_idx, pcol in enumerate(pivots):
                mat[row_idx][pcol] = 1
            for (r, c), val in zip(free_positions, vals):
                mat[r][c] = val
            subspaces.append(tuple(tuple(row) for row in mat))
    return subspaces


def in_rowspace(vec: Tuple[int, ...], rref_rows: Sequence[Tuple[int, ...]], q: int) -> bool:
    """Check whether `vec` lies in the row space of an RREF basis over F_q (q prime)."""
    v = list(vec)
    for row in rref_rows:
        pcol = next(i for i, x in enumerate(row) if x != 0)
        factor = v[pcol]
        if factor != 0:
            for j in range(pcol, len(v)):
                v[j] = (v[j] - factor * row[j]) % q
    return all(x == 0 for x in v)


def greedy_subset_sum_weights(k0: int, total: int) -> List[int]:
    """Construct positive integers w_1, ..., w_{k0} summing to `total` whose subset sums
    cover {0, 1, ..., total}, for k0 <= total < 2^k0.
    """
    assert 1 <= k0 <= total < (1 << k0)
    if k0 == 1:
        return [1]
    w_last = min((total + 1) // 2, total - (k0 - 1))
    return greedy_subset_sum_weights(k0 - 1, total - w_last) + [w_last]


def verify_sharpness_dyadic() -> Dict[str, object]:
    """Verify the dyadic sharpness construction for F(d, a) = (2^d - 1)(a + 2)."""
    checked = 0
    for d in range(0, 6):
        basis_pts = [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]
        for a in range(0, 4):
            target_N = ((1 << d) - 1) * (a + 2)
            weights = [((1 << j) * (a + 2)) for j in range(d)]
            assert sum(weights) == target_N
            covered: Set[int] = set()
            # Proper coordinate subspaces W_S = span{e_j : j in S}, S != {0, ..., d-1}
            for mask in range(0, (1 << d) - 1):
                dim_W = mask.bit_count()
                codim_W = d - dim_W
                mu_W = sum(weights[j] for j in range(d) if (mask >> j) & 1)
                for val in range(mu_W, mu_W + codim_W + a + 1):
                    covered.add(val)
            expected = set(range(target_N))
            assert expected.issubset(covered), f"Failed sharpness at d={d}, a={a}"
            checked += 1
    return {"dyadic_sharpness_cases_passed": checked, "d_range": "0..5", "a_range": "0..3"}


def partitions_into_m_nonneg(total: int, m: int) -> itertools.chain:
    """Generate all m-tuples of non-negative integers summing to `total`."""
    if m == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in partitions_into_m_nonneg(total - x, m - 1):
            yield (x,) + rest


def verify_exhaustive_boosted_boundary() -> Dict[str, object]:
    """Exhaustively verify that N = (2^d - 1)(a + 2) + 1 cannot be (d, a)-covered on PG(d-1, 2)
    for (d, a) in {(1, 0), (1, 1), (2, 0), (2, 1)}.
    """
    results = {}
    for d, a in [(1, 0), (1, 1), (2, 0), (2, 1)]:
        N = ((1 << d) - 1) * (a + 2) + 1
        pts = proj_points(d, 2)
        # Precompute proper subspaces and which points they contain
        proper_subs: List[Tuple[int, List[int]]] = []
        for dim_W in range(0, d):
            for rref in rref_subspaces(d, dim_W, 2):
                idxs = [i for i, p in enumerate(pts) if in_rowspace(p, rref, 2)]
                proper_subs.append((d - dim_W, idxs))
        checked = 0
        for mults in partitions_into_m_nonneg(N, len(pts)):
            checked += 1
            covered: Set[int] = set()
            for codim_W, idxs in proper_subs:
                mu_W = sum(mults[i] for i in idxs)
                for v in range(mu_W, mu_W + codim_W + a + 1):
                    if v < N:
                        covered.add(v)
            assert len(covered) < N, f"Unexpected covering at d={d}, a={a}, mults={mults}"
        results[f"d={d},a={a},N={N}"] = {
            "num_points_PG": len(pts),
            "multisets_checked": checked,
            "any_covering_found": False,
        }
    return results


def verify_sufficiency_construction() -> Dict[str, object]:
    """Verify the explicit coordinate-basis r-FCS construction by enumerating ALL
    (k - r)-dimensional subspaces of F_q^k.
    """
    summary = {}
    for q, max_k in [(2, 5), (3, 4)]:
        total_cases = 0
        for k in range(1, max_k + 1):
            basis = [tuple(1 if i == j else 0 for i in range(k)) for j in range(k)]
            for r in range(1, k + 1):
                dim_sub = k - r
                subs = rref_subspaces(k, dim_sub, q)
                # Precompute which basis vectors lie in each subspace
                sub_basis_masks = [
                    [j for j in range(k) if in_rowspace(basis[j], rref, q)]
                    for rref in subs
                ]
                k0 = k - r + 1
                max_n = (1 << k0) + r - 2
                for n in range(k, max_n + 1):
                    w_first = greedy_subset_sum_weights(k0, n - r + 1)
                    weights = w_first + [1] * (r - 1)
                    assert len(weights) == k and sum(weights) == n and all(w >= 1 for w in weights)
                    spectrum = {sum(weights[j] for j in mask) for mask in sub_basis_masks}
                    expected = set(range(0, n - r + 1))
                    assert spectrum == expected, (
                        f"Mismatch for q={q}, k={k}, r={r}, n={n}: got {spectrum}, expected {expected}"
                    )
                    total_cases += 1
        summary[f"F_{q}_up_to_k={max_k}"] = {
            "parameter_triples_verified": total_cases,
            "all_exact_rFCS": True,
        }
    return summary


def main() -> int:
    report = {
        "sharpness_dyadic": verify_sharpness_dyadic(),
        "exhaustive_boosted_boundary_PG_d_minus_1_over_F2": verify_exhaustive_boosted_boundary(),
        "sufficiency_construction_full_subspace_enumeration": verify_sufficiency_construction(),
    }
    text = json.dumps(report, indent=2)
    print(text)
    out_path = "/working_dir/c_59d942dce8039963/artifacts/rfcs_item5/verification_certificate.txt"
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(text + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
