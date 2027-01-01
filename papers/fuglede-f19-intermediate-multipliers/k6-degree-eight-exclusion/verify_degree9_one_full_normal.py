#!/usr/bin/env python3
"""
Exact verifier proving f_X <= 1 unconditionally for k = 6, d_X >= 9 at p = 19:
- d_X >= 11: d_X > 2k - 2 = 10 => f_X <= 1 (Peng-Wu Appendix A).
- d_X = 10: deg H_0 = 0 => 0 surviving multisets across all 86 affine orbits of J (verify_k6_d10_f_le_1.py).
- d_X = 9:  deg H_0 <= 1, so H_0(i, j) = a + b*i + c*j and every row i in I has
    m_{ij} = [(c_{0,i} + c_{1,i} * j) / G_J'(j)]_19 in [0, 6] summing to 19,
  where c_{0,i} = (a + b*i) / G_I'(i) and c_{1,i} = c / G_I'(i).
  Exhaustive search over all 86 affine orbits of 6-subsets J of F_19 yields a UNIQUE
  surviving orbit J = (0, 1, 2, 3, 4, 10) and a UNIQUE multiset of 6 rows summing to (19,...,19):
    row 0: (c0=2, c1=2)   x2  (ratio c0/c1 = 1 mod 19)
    row 1: (c0=2, c1=11)  x3  (ratio c0/c1 = 14 mod 19)
    row 2: (c0=9, c1=1)   x1  (ratio c0/c1 = 9 mod 19)
  Since c_{1,i} != 0 for all rows (c != 0), we have c_{0,i}/c_{1,i} = (a + b*i)/c.
  Because row 1 appears for 3 distinct elements i in I with the same ratio 14, the linear
  function (a + b*i)/c must be constant (b = 0), contradicting the 3 distinct ratios {1, 14, 9}.
  Hence f_X <= 1 unconditionally for ALL d_X >= 9 at k = 6, p = 19.
"""
from itertools import combinations
import time

P = 19
K = 6
inv = [0] + [pow(a, P - 2, P) for a in range(1, P)]

def affine_orbits(k):
    seen = set(); reps = []
    for rest in combinations(range(2, P), k - 2):
        J = (0, 1) + rest
        best = None
        for a in range(1, P):
            for b in range(P):
                img = tuple(sorted((a * x + b) % P for x in J))
                if best is None or img < best: best = img
        if best not in seen:
            seen.add(best); reps.append(best)
    return reps

def main():
    t0 = time.time()
    reps = affine_orbits(K)
    assert len(reps) == 86
    surv_orbits = []
    joint_surv = 0
    for J in reps:
        inv_gp = []
        for j in J:
            prod = 1
            for v in J:
                if v != j: prod = (prod * (j - v)) % P
            inv_gp.append(inv[prod])
        valid = []
        for c0 in range(P):
            for c1 in range(P):
                if c0 == 0 and c1 == 0: continue
                row = tuple(((c0 + c1 * J[idx]) * inv_gp[idx]) % P for idx in range(K))
                if max(row) <= K and sum(row) == P:
                    valid.append((c0, c1, row))
        nR = len(valid)
        found = []
        def dfs(start, left, col, chosen):
            if left == 0:
                if all(c == P for c in col):
                    found.append(list(chosen))
                return
            for i in range(start, nR):
                rw = valid[i][2]
                ncol = [col[idx] + rw[idx] for idx in range(K)]
                if all(c <= P for c in ncol) and all(c + (left - 1) * K >= P for c in ncol):
                    dfs(i, left - 1, ncol, chosen + [i])
        dfs(0, K, [0]*K, [])
        if found:
            surv_orbits.append((J, len(found)))
            for ms in found:
                # Check joint H_0(i, j) = a + b*i + c*j compatibility:
                c1s = [valid[m][1] for m in ms]
                if all(x == 0 for x in c1s):
                    # Impossible since deg_row = 0 has 0 solutions, but check anyway
                    joint_surv += 1
                elif any(x == 0 for x in c1s):
                    # Impossible since c1_i = c / G_I'(i) is either all zero or all nonzero
                    continue
                else:
                    ratios = [(valid[m][0] * inv[valid[m][1]]) % P for m in ms]
                    # If any ratio repeats across >= 2 distinct i in I, b == 0 so ALL ratios must be equal!
                    if len(set(ratios)) == 1 or len(set(ratios)) == K:
                        joint_surv += 1
    dt = time.time() - t0
    assert surv_orbits == [((0, 1, 2, 3, 4, 10), 1)] and joint_surv == 0
    print(f"[PASS] k=6, d=9 (deg H_0 <= 1): 86 orbits checked in {dt:.3f}s; "
          f"single-sided survivors={surv_orbits}, joint H_0(i,j) survivors={joint_surv}.")
    print("Consequence: f_X <= 1 unconditionally for ALL d_X >= 9 at k = 6, p = 19.")

if __name__ == "__main__":
    main()
