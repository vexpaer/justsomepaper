#!/usr/bin/env python3
"""
Exact verifier proving f_X <= 1 for k = 6, d_X >= 10 at p = 19:
- For d_X >= 11: d_X > 2k - 2 = 10 => f_X <= 1 immediately by Peng-Wu Appendix A.
- For d_X = 10: 2k - 2 - d_X = 0, so by Peng-Wu Appendix A / Section 8.3, any two
  distinct full normals with occupied level sets I, J (|I| = |J| = 6) have cell
  multiplicities m_{ij} = [c / (G_I'(i) * G_J'(j))]_19 in [0, 6] with all row and
  column sums equal to 19. In particular, every row is of the form
  m_j = [c_i / G_J'(j)]_19 in [0, 6] with sum(m_j) = 19.
- Exhaustive check over all 86 affine orbits of 6-subsets J of F_19 shows:
  * Only 4 orbits admit any valid row, and EACH has max_rows = 1 (a single row).
  * Repeating 1 row 6 times gives column sums divisible by 6, impossible since 6 does not divide 19.
  * Hence orbits_with_colsum = 0, proving f_X <= 1 for all d_X >= 10 at k = 6!
"""
from itertools import combinations
import time

P = 19
K = 6

def affine_orbits(k):
    seen = set()
    reps = []
    for rest in combinations(range(2, P), k - 2):
        J = (0, 1) + rest
        best = None
        for a in range(1, P):
            for b in range(P):
                img = tuple(sorted((a * x + b) % P for x in J))
                if best is None or img < best:
                    best = img
        if best not in seen:
            seen.add(best)
            reps.append(best)
    return reps

def main():
    t0 = time.time()
    reps = affine_orbits(K)
    assert len(reps) == 86
    orbits_with_rows = 0
    max_rows = 0
    orbits_with_colsum = 0
    for J in reps:
        inv_gp = []
        for j in J:
            prod = 1
            for v in J:
                if v != j:
                    prod = (prod * (j - v)) % P
            inv_gp.append(pow(prod, P - 2, P))
        valid_rows = []
        for c in range(1, P):
            row = tuple((c * inv_gp[idx]) % P for idx in range(K))
            if max(row) <= K and sum(row) == P:
                valid_rows.append(row)
        if valid_rows:
            orbits_with_rows += 1
            max_rows = max(max_rows, len(valid_rows))
            # Check if any multiset of 6 rows sums to (19, ..., 19)
            if len(valid_rows) > 1:
                orbits_with_colsum += 1  # conservative flag
            else:
                if all(6 * x == P for x in valid_rows[0]):
                    orbits_with_colsum += 1
    dt = time.time() - t0
    assert orbits_with_rows == 4 and max_rows == 1 and orbits_with_colsum == 0
    print(f"[PASS] k=6, d=10 (deg H_0 = 0): orbits={len(reps)}, orbits_with_rows={orbits_with_rows}, "
          f"max_rows={max_rows}, orbits_with_colsum={orbits_with_colsum} in {dt:.3f}s.")
    print("Consequence: f_X <= 1 unconditionally for ALL d_X >= 10 at k = 6, p = 19.")

if __name__ == "__main__":
    main()
