#!/usr/bin/env python3
"""
Exact, self-contained verifier proving that k = 6, d = 15 (j = 3, cubic) has ZERO
non-full injective pencils at p = 19 (all lengths >= 5).

Consequences (with zero preset constants):
1. d_X <= 14 unconditionally for k = 6 at p = 19.
2. Every non-full injective pencil for k = 6 has length >= 6 (i.e. a(d) >= 6 for all d <= 14).

Proof structure:
- Enumerate all centered cubics c3*t^3 + c1*t + c0 (c3 != 0) of mass N=114 at p=19, k=6.
- Generate all partitions of H = 39 of length >= 5 from the resulting weight set.
- For len = 5: by PGL(2,19) fix 3 lines at x (slope 0), x+y (slope 1), y (slope inf), and
  2 remaining slopes s0 < s1 in {2..18}. By 2D translation fix alpha(x) = alpha(y) = 0.
  The 3 quadratic equations (x^2, xy, y^2) form an invertible 3x3 Vandermonde system on
  (a0*alpha0, a1*alpha1, a3*alpha3), forcing ALL 5 translations alpha_i = 0!
  Then check the 4 cubic equations (1D nullspace, 18 nonzero scalings), 2 linear equations
  (c1_i), and constant equation mod 19 across all 5! permutations of the partition.
- For len = 6: the ONLY partition is [6, 6, 6, 6, 6, 9], where EVERY z=6 and z=9 centered
  cubic has c1 = 0 (verified dynamically). Fix 3 lines at x, x+y, y and choose 3 slopes
  s0 < s1 < s2 in {2..18}. By 2D translation fix alpha(x) = alpha(y) = 0, leaving 4
  translations (b0, b1, b2, b3) with b_i = a_i * alpha_i in the 1D nullspace of the 3
  quadratic equations (19 values). Check cubic (2D nullspace -> 10*18 = 180 non-degenerate
  scalings), linear (d_i = a_i * alpha_i^2), and constant mod 19 equations.
"""
from itertools import combinations, permutations
import time

P = 19; K = 6; N = K * P; H = K * (P - K) // 2  # 114, 39
inv = [0] + [pow(a, P - 2, P) for a in range(1, P)]

def enum_centered_cubics():
    by_z = {}
    for c3 in range(1, P):
        for c1 in range(P):
            for c0 in range(P):
                s = 0; sq = 0; zeros = 0
                for x in range(P):
                    v = (c3 * x * x * x + c1 * x + c0) % P
                    s += v; sq += v * v
                    if v == 0: zeros += 1
                diff = N - s
                if diff >= 0 and diff % P == 0:
                    m = diff // P
                    if m <= zeros:
                        e = sq + m * P * P - N * K
                        assert e % (2 * P) == 0
                        z = e // (2 * P)
                        by_z.setdefault(z, []).append((c3, c1, c0, m))
    return by_z

def gen_partitions(weights, target, min_len):
    res = []
    def bt(idx, rem, cur):
        if rem == 0:
            if len(cur) >= min_len:
                res.append(tuple(cur))
            return
        for i in range(idx, len(weights)):
            w = weights[i]
            if w > rem: break
            bt(i, rem - w, cur + [w])
    bt(0, target, [])
    return res

def check_len5(part, by_z):
    # Index by (z, c3) -> list of (c1, c0)
    by_zc3 = {}
    for z in set(part):
        for c3, c1, c0, m in by_z[z]:
            by_zc3.setdefault((z, c3), []).append((c1, c0))

    # Distinct assignments of part to the 5 ordered slots (s0, s1, 0, 1, inf)
    # Wait: s0 < s1 are symmetric, and we can fix slot 4 (inf) to the unique/rarest element
    # or simply test all distinct permutations up to swapping slots (0, 1)!
    perms = set()
    for pr in permutations(part):
        if pr[0] <= pr[1]:
            perms.add(pr)

    # Constant term mod 19 for len = 5: sum c0_i == (5 - 1) * 6 = 24 == 5 (mod 19)
    target_c0 = ((5 - 1) * K) % P
    surv = 0

    for s0, s1 in combinations(range(2, P), 2):
        # 4 finite slopes: s = [s0, s1, 0, 1], plus inf at index 4
        s = [s0, s1, 0, 1]
        # Unique cubic nullspace vector b[0..4] (up to nonzero scalar lam in 1..18):
        # b[i] = 1 / prod_{j!=i} (s[i] - s[j]) for i=0..3, b[4] = -sum b[i] s[i]^3
        b = []
        for i in range(4):
            prod = 1
            for j in range(4):
                if j != i: prod = (prod * (s[i] - s[j])) % P
            b.append(inv[prod])
        b4 = (-sum(b[i] * pow(s[i], 3, P) for i in range(4))) % P
        if b4 == 0: continue
        b.append(b4)

        for lam in range(1, P):
            a = [(lam * bi) % P for bi in b]
            for pr in perms:
                lists = [by_zc3.get((pr[i], a[i])) for i in range(5)]
                if any(lst is None for lst in lists):
                    continue
                # Check linear eqs (x and y):
                # x: c1_0 + c1_1 + c1_2 + c1_3 == 0
                # y: s0*c1_0 + s1*c1_1 + c1_3 + c1_4 == 0
                # and constant eq: sum c0_i == target_c0 (mod 19)
                for c1_0, c0_0 in lists[0]:
                    for c1_1, c0_1 in lists[1]:
                        for c1_2, c0_2 in lists[2]:
                            for c1_3, c0_3 in lists[3]:
                                if (c1_0 + c1_1 + c1_2 + c1_3) % P != 0:
                                    continue
                                for c1_4, c0_4 in lists[4]:
                                    if (s0*c1_0 + s1*c1_1 + c1_3 + c1_4) % P != 0:
                                        continue
                                    if (c0_0 + c0_1 + c0_2 + c0_3 + c0_4) % P == target_c0:
                                        surv += 1
    return surv

def check_len6_pure(part, by_z):
    # Verify dynamically that all cubics for weights in part have c1 == 0!
    for z in set(part):
        assert all(c1 == 0 for _, c1, _, _ in by_z[z]), f"Nonzero c1 found at z={z}"
    # Build lookup z -> {c3: c0} (note each c3 has unique c0 for z=6,9, verify!)
    zc3_c0 = {}
    for z in set(part):
        d = {}
        for c3, c1, c0, m in by_z[z]:
            assert c3 not in d, f"Multiple c0 for z={z}, c3={c3}"
            d[c3] = c0
        zc3_c0[z] = d

    # For [6,6,6,6,6,9], by PGL(2,19) fix the unique z=9 at slope inf (index 5),
    # and all 5 finite slopes (s0, s1, s2, 0, 1) have z=6!
    assert part == (6, 6, 6, 6, 6, 9)
    z6_map = zc3_c0[6]
    z9_map = zc3_c0[9]
    target_c0 = ((6 - 1) * K) % P  # 30 == 11 mod 19
    surv = 0

    for s0, s1, s2 in combinations(range(2, P), 3):
        s = [s0, s1, s2, 0, 1]
        in_s = set(s)
        # 2D nullspace of sum_{i=0}^4 a_i s_i^r = 0 (r=0..2), with a_5 = -sum a_i s_i^3 != 0:
        # Up to nonzero scaling mu in 1..18:
        #   a_i = mu * (s_i + lam) / prod_{j!=i}(s_i - s_j),  a_5 = -mu (mod 19)
        # where -lam not in s!
        bA = []
        for i in range(5):
            prod = 1
            for j in range(5):
                if j != i: prod = (prod * (s[i] - s[j])) % P
            bA.append(inv[prod])

        # Precompute 1D nullspace of quadratic eqs for the 4 active slopes [s0, s1, s2, 1] (indices 0,1,2,4; index 3 is slope 0 with alpha=0):
        # sum_{k in {0,1,2,4}} b_k * s_k^r = 0 for r = 0, 1, 2
        q_idx = [0, 1, 2, 4]
        qb = []
        for p_i in range(4):
            prod = 1
            for p_j in range(4):
                if p_j != p_i: prod = (prod * (s[q_idx[p_i]] - s[q_idx[p_j]])) % P
            qb.append(inv[prod])

        for lam in range(P):
            if (-lam) % P in in_s: continue
            base_a = [((s[i] + lam) * bA[i]) % P for i in range(5)] + [P - 1]
            for mu in range(1, P):
                a5 = (mu * base_a[5]) % P
                if a5 not in z9_map: continue
                a = [(mu * x) % P for x in base_a]
                if not all(a[i] in z6_map for i in range(5)): continue
                # Constant term from pure c0_i:
                c0_sum = (sum(z6_map[a[i]] for i in range(5)) + z9_map[a5]) % P
                # Now b_k = a_k * alpha_k = t * qb[p_i] for t in 0..18!
                # Linear eqs: d_k = a_k * alpha_k^2 = b_k^2 / a_k = t^2 * qb[p_i]^2 / a_k!
                #   x: sum d_k == 0  and  y: sum s_k * d_k == 0!
                # Constant shift from -a_k * alpha_k^3 = -t^3 * qb[p_i]^3 / a_k^2!
                inv_a = [inv[a[k]] for k in q_idx]
                L0 = sum((qb[p_i] * qb[p_i] * inv_a[p_i]) % P for p_i in range(4)) % P
                L1 = sum((s[q_idx[p_i]] * qb[p_i] * qb[p_i] * inv_a[p_i]) % P for p_i in range(4)) % P
                C3 = sum((pow(qb[p_i], 3, P) * inv_a[p_i] * inv_a[p_i]) % P for p_i in range(4)) % P
                for t in range(P):
                    if t != 0 and (L0 != 0 or L1 != 0):
                        continue
                    # Total constant term mod 19: c0_sum - t^3 * C3 == target_c0 (mod 19)
                    if (c0_sum - pow(t, 3, P) * C3) % P == target_c0:
                        surv += 1
    return surv

def main():
    t0 = time.time()
    by_z = enum_centered_cubics()
    weights = sorted(by_z.keys())
    parts = gen_partitions(weights, H, 5)
    print(f"k=6, d=15 (j=3): weights={weights}, partitions(len>=5)={parts}")
    total_surv = 0
    for part in parts:
        if len(part) == 5:
            s = check_len5(part, by_z)
        else:
            s = check_len6_pure(part, by_z)
        print(f"  {list(part)} (len={len(part)}): survivors = {s}")
        total_surv += s
    dt = time.time() - t0
    assert total_surv == 0
    print(f"[PASS] ALL {len(parts)} partitions at k=6, d=15 (j=3) KILLED (0 survivors) in {dt:.3f}s.")
    print("Consequence: d_X <= 14 and a(d) >= 6 unconditionally for k = 6 at p = 19.")

if __name__ == "__main__":
    main()
