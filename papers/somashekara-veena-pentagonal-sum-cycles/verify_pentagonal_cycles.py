#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verification script for:
Somashekara & Veena (2012) Cycle Pentagonal Sum Labeling Open Problem
(Gallian 2026 Dynamic Survey, 29th ed., Section 7.20, ref. [3656]).

Verifies:
1. Pentagonal sum parity obstruction for n ≡ 1 (mod 4) and impossibility for n = 3.
2. Exact subset-sum obstruction for n in {4, 6, 10}: no subset of {P_1,...,P_n} of size n/2
   sums to (1/2) * sum_{k=1}^n P_k.
3. All 4 finite cycle witnesses (n = 7, 11, 12, 14).
4. Universal 8-block zipper + 4-edge top cap construction on the 6 ordered base paths
   (m0 in {4, 11, 14, 15, 16, 18}) for all n <= 2000.
"""

def pent(k: int) -> int:
    """k-th pentagonal number P_k = k(3k - 1)/2 for k >= 1."""
    assert k >= 1
    return k * (3 * k - 1) // 2

def verify_cycle(labels: list[int]) -> None:
    n = len(labels)
    assert n >= 3
    assert all(isinstance(x, int) and x >= 0 for x in labels), "Labels must be nonnegative integers"
    assert len(set(labels)) == n, f"Vertex labels not distinct for n={n}"
    edge_sums = [labels[i] + labels[(i + 1) % n] for i in range(n)]
    target = [pent(k) for k in range(1, n + 1)]
    assert sorted(edge_sums) == target, f"Edge sums mismatch for n={n}"

def has_half_subset_sum(n: int) -> bool:
    total = sum(pent(k) for k in range(1, n + 1))
    if total % 2 != 0:
        return False
    half = total // 2
    k_half = n // 2
    # Exact DP over (count, sum)
    dp = {0: {0}}
    for k in range(1, n + 1):
        p = pent(k)
        new_dp = {c: set(s) for c, s in dp.items()}
        for c, sums in dp.items():
            if c + 1 <= k_half:
                nxt = new_dp.setdefault(c + 1, set())
                for s in sums:
                    if s + p <= half:
                        nxt.add(s + p)
        dp = new_dp
    return half in dp.get(k_half, set())

def build_zipper_cycle(m0: int, base: list[int], t: int) -> list[int]:
    assert len(base) == m0 + 1
    L0 = base[0]
    R0 = base[-1]
    assert R0 - L0 == 6

    def L0_at(j: int) -> int:
        return L0 + 4 * j * (3 * m0 + 12 * j + 1)

    def R0_at(j: int) -> int:
        return R0 + 4 * j * (3 * m0 + 12 * j + 1)

    def L_block(j: int) -> tuple[int, int, int, int]:
        l0 = L0_at(j)
        l1 = pent(m0 + 8 * j + 1) - l0
        l2 = pent(m0 + 8 * j + 3) - l1
        l3 = pent(m0 + 8 * j + 6) - l2
        return (l0, l1, l2, l3)

    def R_block(j: int) -> tuple[int, int, int, int]:
        r0 = R0_at(j)
        r1 = pent(m0 + 8 * j + 2) - r0
        r2 = pent(m0 + 8 * j + 4) - r1
        r3 = pent(m0 + 8 * j + 5) - r2
        return (r0, r1, r2, r3)

    cyc = list(base[:-1])  # length m0
    for j in range(t):
        cyc.extend(R_block(j))
    rt = R0_at(t)
    u = pent(m0 + 8 * t + 1) - rt
    v = pent(m0 + 8 * t + 2) - u
    w = pent(m0 + 8 * t + 4) - v
    cyc.extend([rt, u, v, w])
    if t >= 1:
        cyc.append(L0_at(t))
        for j in range(t - 1, -1, -1):
            l0, l1, l2, l3 = L_block(j)
            cyc.extend([l3, l2, l1])
            if j > 0:
                cyc.append(l0)
    return cyc

def main() -> None:
    # 1. Negative obstructions
    for n in range(3, 2001):
        if n % 4 == 1:
            total = sum(pent(k) for k in range(1, n + 1))
            assert total % 2 == 1, f"Expected odd total for n={n}"
    # n = 3: P_1 + P_2 = 6 > P_3 - ? Wait: 2 f(v_2) = P_2 + P_3 - P_1 = 5 + 12 - 1 = 16 -> f(v_2)=8, f(v_0)=-3 < 0
    assert (pent(1) + pent(3) - pent(2)) == 1 + 12 - 5 == 8 and (pent(1) + pent(2) - pent(3)) < 0
    for n_bad in (4, 6, 10):
        assert not has_half_subset_sum(n_bad), f"Unexpected half-subset sum for n={n_bad}"
    print("[PASS] 1. Negative obstructions verified (n ≡ 1 mod 4 parity, n=3 sign, n=4,6,10 subset-sum).")

    # 2. Finite witnesses
    finite_witnesses = {
        7: [1, 0, 5, 7, 15, 20, 50],
        11: [1, 0, 12, 58, 118, 27, 90, 2, 33, 18, 4],
        12: [1, 0, 5, 87, 58, 59, 151, 25, 10, 2, 49, 21],
        14: [0, 1, 11, 24, 186, 101, 44, 48, 22, 29, 147, 100, 17, 5],
    }
    for n, labels in finite_witnesses.items():
        verify_cycle(labels)
    print("[PASS] 2. All 4 finite witnesses (n = 7, 11, 12, 14) verified.")

    # 3. Six infinite zipper families up to n <= 2000
    bases = {
        4: [11, 1, 0, 5, 17],
        11: [85, 32, 3, 2, 10, 12, 39, 31, 145, 0, 1, 91],
        14: [145, 142, 3, 67, 25, 10, 41, 169, 7, 5, 0, 1, 21, 96, 151],
        15: [168, 42, 28, 23, 69, 76, 171, 116, 1, 0, 5, 7, 15, 20, 156, 174],
        16: [195, 92, 25, 10, 82, 128, 119, 26, 44, 7, 5, 0, 1, 21, 155, 175, 201],
        18: [243, 234, 191, 19, 51, 41, 10, 2, 115, 132, 155, 175, 1, 0, 5, 17, 18, 127, 249],
    }
    covered = set(finite_witnesses.keys())
    for m0, base in bases.items():
        t = 0
        while True:
            n = m0 + 8 * t + 4
            if n > 2000:
                break
            cyc = build_zipper_cycle(m0, base, t)
            assert len(cyc) == n
            verify_cycle(cyc)
            covered.add(n)
            t += 1

    expected = {n for n in range(3, 2001) if n % 4 != 1 and n not in (3, 4, 6, 10)}
    assert covered == expected, f"Missing: {sorted(expected - covered)[:10]}"
    print(f"[PASS] 3. All {len(expected)} valid cycle orders in 3 <= n <= 2000 verified (100% coverage).")
    print("ALL_PASS")

if __name__ == "__main__":
    main()
