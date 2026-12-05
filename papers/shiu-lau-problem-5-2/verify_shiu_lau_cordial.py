#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete resolution and
strengthening of Problem 5.2 of Wai Chee Shiu & Gee-Choon Lau,
"Invalid proofs in 'edge k-product cordial labeling of graphs' and their revision",
JCMCC 131 (2026), 237-251 (DOI: 10.61091/jcmcc131-12).
"""

import itertools
import sys


def is_edge_k_product_cordial(m, n, k, mat):
    """Check whether m x n edge-label matrix `mat` in Z_k is edge k-product cordial."""
    ec = [0] * k
    vc = [0] * k
    for i in range(m):
        p = 1
        for j in range(n):
            val = mat[i][j]
            assert 0 <= val < k
            ec[val] += 1
            p = (p * val) % k
        vc[p] += 1
    for j in range(n):
        p = 1
        for i in range(m):
            p = (p * mat[i][j]) % k
        vc[p] += 1
    return (max(ec) - min(ec) <= 1) and (max(vc) - min(vc) <= 1), ec, vc


def check_packing_bound(m, n, k):
    """Return (best_ab, e0_min, v0_max) for the bipartite zero-edge packing inequality."""
    v0_max = (m + n + k - 1) // k
    e0_min = (m * n) // k
    best_ab = max(min(m, v0_max - b) * b for b in range(0, min(n, v0_max) + 1))
    return best_ab, e0_min, v0_max


def exhaustive_exists(m, n, k):
    """Brute-force search over all balanced edge labelings of K_{m, n} in Z_k."""
    E = m * n
    lo, hi = E // k, (E + k - 1) // k
    # Backtrack with edge-count pruning
    ec = [0] * k
    mat = [[0] * n for _ in range(m)]

    def bt(idx, rem_hi):
        if idx == E:
            ok, _, _ = is_edge_k_product_cordial(m, n, k, mat)
            return ok
        i, j = divmod(idx, n)
        for c in range(k):
            if ec[c] >= hi:
                continue
            new_rem_hi = rem_hi - (1 if ec[c] == lo else 0)
            if new_rem_hi < 0:
                continue
            # Also check remaining edges suffice to bring all colors up to lo
            mat[i][j] = c
            ec[c] += 1
            if bt(idx + 1, new_rem_hi):
                return True
            ec[c] -= 1
        return False

    rem_hi = E % k if E % k != 0 else 0
    return bt(0, rem_hi)


def main():
    # 1. Verify Theorem 1 (strengthened Problem 5.2: r1 + r2 <= k <= r1 * r2 => best_ab < e0_min)
    checked_t1 = 0
    for k in range(2, 25):
        for q1 in range(0, 12):
            for q2 in range(0, q1 + 1):
                for r1 in range(k):
                    for r2 in range(k):
                        if r1 + r2 <= k <= r1 * r2:
                            m, n = k * q1 + r1, k * q2 + r2
                            best_ab, e0_min, _ = check_packing_bound(m, n, k)
                            assert best_ab < e0_min, f"Theorem 1 failed at {(m, n, k)}"
                            checked_t1 += 1
    print(f"[PASS] Theorem 1 (r1 + r2 <= k <= r1 * r2): {checked_t1:,} instances verified, 0 failures")

    # 2. Verify Theorem 2 (m >= k and n >= k => best_ab < e0_min for all k >= 2)
    checked_t2 = 0
    for k in range(2, 20):
        for m in range(k, 3 * k + 5):
            for n in range(m, 3 * k + 5):
                best_ab, e0_min, _ = check_packing_bound(m, n, k)
                assert best_ab < e0_min, f"Theorem 2 failed at {(m, n, k)}"
                checked_t2 += 1
    print(f"[PASS] Theorem 2 (m >= k, n >= k): {checked_t2:,} instances verified, 0 failures")

    # 3. Exhaustive brute-force verification on small K_{m,n}
    exhaustive_cases = [
        (2, 2, 2, False),  # m=n=k=2 (Theorem 2)
        (2, 2, 3, True),   # r1+r2=4 > 3=k (sharpness!)
        (2, 2, 4, False),  # r1+r2=4 = k = r1*r2 (strengthened boundary!)
        (2, 3, 5, False),  # r1+r2=5 = k < 6=r1*r2 (strengthened boundary!)
        (2, 3, 6, False),  # r1+r2=5 < 6 = k = r1*r2 (Problem 5.2!)
    ]
    for m, n, k, expected in exhaustive_cases:
        res = exhaustive_exists(m, n, k)
        assert res == expected, f"Exhaustive mismatch on K_{{{m},{n}}}, k={k}: got {res}, expected {expected}"
        print(f"[PASS] Exhaustive search K_{{{m},{n}}}, k={k}: exists={res}")

    # 4. Verify explicit sharpness witnesses
    ok_22, ec_22, vc_22 = is_edge_k_product_cordial(2, 2, 3, [[0, 2], [1, 1]])
    assert ok_22 and ec_22 == [1, 2, 1] and vc_22 == [2, 1, 1]
    print(f"[PASS] Sharpness K_{{2,2}}, k=3: Ef={ec_22}, Vf={vc_22}")

    ok_23, ec_23, vc_23 = is_edge_k_product_cordial(2, 3, 7, [[1, 2, 5], [4, 6, 3]])
    assert ok_23 and ec_23 == [0, 1, 1, 1, 1, 1, 1] and vc_23 == [0, 1, 1, 1, 1, 1, 0]
    print(f"[PASS] Sharpness K_{{2,3}}, k=7: Ef={ec_23}, Vf={vc_23}")

    # 5. Verify explicit infinite star family K_{1, n} for all 2 <= k <= 15, k <= n <= 60
    star_checked = 0
    for k in range(2, 16):
        for n in range(k, 61):
            mat = [[(j + 1) % k for j in range(n)]]
            ok, _, _ = is_edge_k_product_cordial(1, n, k, mat)
            assert ok, f"Star construction failed for K_{{1,{n}}}, k={k}"
            star_checked += 1
    print(f"[PASS] Infinite star family K_{{1,n}} (2 <= k <= 15, k <= n <= 60): {star_checked} instances verified")

    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
