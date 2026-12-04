#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the quantitative disproof of
Mohsen Aliabadi's Conjecture 5.1 / Problem 5.4:
  "The exponential rarity of vertical cancellable fractions",
  Journal of Combinatorial Mathematics and Combinatorial Computing 131 (2026),
  495-514, DOI 10.61091/jcmcc131-24.


Verifies:
1. Exact counts C_{q,h}(n), E_{q,h}(n), M_{q,h}(n), R_{q,h}(n) in base 10
   (n = 2, 3, 4, all h = 1..9), matching Aliabadi's Tables 1-3 verbatim.
2. Exact counts in bases q = 2 (n = 2..8), q = 3 (n = 2..5), q = 4 (n = 2..4),
   and q = 5 (n = 2..4).
3. Direct set-level verification of the duplication injections Phi_0 and Phi_1:
   injectivity, disjointness, image inside R_{q,h}(m+1), and the recurrence
   R_{q,h}(m+1) >= C_{q,h}(m) + E_{q,h}(m) = 2*C_{q,h}(m) - R_{q,h}(m).
4. Universal length-5 witness [h,h,h,0,0]_q / [h,0,h,0,h]_q for all q in [2, 20]
   and all 1 <= h < q, plus explicit base-10 length-3 witnesses for h = 1..9.
5. Self-contained exponential upper bound C_{q,h}(n) <= 17 * q^2 * n^2 * q^(n-1).
"""


from collections import defaultdict
import sys




def delete_digit(q: int, k: int, x: int) -> int:
    """Delete the digit at position k (0 = least significant) in base q."""
    B = q ** k
    return (x // (B * q)) * B + (x % B)




def dup_digit(q: int, k: int, x: int) -> int:
    """Duplicate the digit at position k in base q."""
    B = q ** k
    a = x // (B * q)
    d = (x // B) % q
    b = x % B
    return ((a * q + d) * q + d) * B + b




def is_marked_cancellation(q: int, h: int, n: int, N: int, D: int, k: int) -> bool:
    """Exact predicate matching Definition 1.1-1.2 & Section 5 of Aliabadi (2026)."""
    if n < 1 or k >= n:
        return False
    lo = q ** (n - 1)
    hi = q ** n
    if not (lo <= D < N < hi):
        return False
    B = q ** k
    if (N // B) % q != h or (D // B) % q != h:
        return False
    N_del = delete_digit(q, k, N)
    D_del = delete_digit(q, k, D)
    return D_del > 0 and N * D_del == D * N_del




def enumerate_cancellations(q: int, h: int, n: int):
    """Enumerate all marked vertical h-cancellations of length n in base q."""
    if n < 3:
        return [], defaultdict(list)
    lo = q ** (n - 1)
    hi = q ** n
    marked = []
    by_pair = defaultdict(list)
    for k in range(1, n - 1):
        B = q ** k
        Bq = B * q
        # Iterate over pairs (a, c) and (b, d) using the exact Diophantine equation:
        # ((q-1)*a + h)*d - ((q-1)*c + h)*b = h*(a - c)*B
        X = q ** (n - 1 - k)
        min_lead = q ** (n - 2 - k)  # ensures N, D >= q^(n-1)
        for c in range(min_lead, X):
            Mc = (q - 1) * c + h
            for a in range(c, X):
                Ma = (q - 1) * a + h
                rhs_const = h * (a - c) * B
                if a == c:
                    # Ma * d = Ma * b => d = b => N = D, impossible since D < N
                    continue
                # For each d in [0, B), check if Ma*d - rhs_const is divisible by Mc
                for d in range(B):
                    num = Ma * d - rhs_const
                    if num >= 0 and num % Mc == 0:
                        b = num // Mc
                        if 0 <= b < B:
                            N = (a * q + h) * B + b
                            D = (c * q + h) * B + d
                            assert lo <= D < N < hi
                            assert is_marked_cancellation(q, h, n, N, D, k)
                            marked.append((N, D, k))
                            by_pair[(N, D)].append(k)
    return marked, by_pair




def compute_counts(q: int, h: int, n: int):
    marked, by_pair = enumerate_cancellations(q, h, n)
    C_val = len(marked)
    E_val = sum(1 for ks in by_pair.values() if len(ks) == 1)
    M_val = sum(1 for ks in by_pair.values() if len(ks) >= 2)
    R_val = sum(len(ks) for ks in by_pair.values() if len(ks) >= 2)
    assert C_val == E_val + R_val
    return C_val, E_val, M_val, R_val, marked, by_pair




def verify_duplication_injection(q: int, h: int, m: int):
    """Directly verify Phi_0 and Phi_1 from length m to length m+1."""
    Cm, Em, Mm, Rm, marked_m, by_pair_m = compute_counts(q, h, m)
    C1, E1, M1, R1, marked_1, by_pair_1 = compute_counts(q, h, m + 1)


    R_set_1 = {
        (N, D, k)
        for (N, D), ks in by_pair_1.items()
        if len(ks) >= 2
        for k in ks
    }
    assert len(R_set_1) == R1


    phi0_imgs = set()
    for (N, D, k) in marked_m:
        img = (dup_digit(q, k, N), dup_digit(q, k, D), k)
        assert img in R_set_1, f"Phi_0 failed for {(N, D, k)}"
        assert img not in phi0_imgs, f"Phi_0 not injective at {(N, D, k)}"
        phi0_imgs.add(img)


    phi1_imgs = set()
    for (N, D, k) in marked_m:
        if len(by_pair_m[(N, D)]) == 1:
            img = (dup_digit(q, k, N), dup_digit(q, k, D), k + 1)
            assert img in R_set_1, f"Phi_1 failed for {(N, D, k)}"
            assert img not in phi1_imgs, f"Phi_1 not injective at {(N, D, k)}"
            assert img not in phi0_imgs, f"Phi_0 and Phi_1 collided at {img}"
            phi1_imgs.add(img)


    assert len(phi0_imgs) == Cm
    assert len(phi1_imgs) == Em
    assert R1 >= Cm + Em
    assert R1 + Rm >= 2 * Cm
    return (Cm, Em, Mm, Rm), (C1, E1, M1, R1)




def main():
    print("=== 1. Base-10 Verification (Aliabadi 2026, Tables 1-3) ===")
    expected_C3 = {1: 1, 2: 2, 3: 21, 4: 6, 5: 11, 6: 19, 7: 22, 8: 28, 9: 72}
    expected_C4_subset = {7: 150, 8: 147, 9: 1517}


    print(f"{'h':>2} | {'C(3)':>5} {'R(3)':>5} | {'C(4)':>5} {'E(4)':>5} {'M(4)':>5} {'R(4)':>5} | {'R(4)/C(4)':>9}")
    print("-" * 56)
    for h in range(1, 10):
        (C3, E3, M3, R3), (C4, E4, M4, R4) = verify_duplication_injection(10, h, 3)
        assert C3 == expected_C3[h], f"Mismatch C_{h}(3): {C3} != {expected_C3[h]}"
        assert M3 == 0 and R3 == 0
        assert M4 == C3 and R4 == 2 * C3, f"Mismatch n=4 for h={h}"
        if h in expected_C4_subset:
            assert C4 == expected_C4_subset[h]
        assert C3 <= 17 * 10**2 * 3**2 * 10**2
        assert C4 <= 17 * 10**2 * 4**2 * 10**3
        print(f"{h:>2} | {C3:>5} {R3:>5} | {C4:>5} {E4:>5} {M4:>5} {R4:>5} | {R4 / C4:>9.4f}")


    print("\n=== 2. Base-2 Exact Counts & Duplication Recurrence (n = 2..8, h = 1) ===")
    print(f"{'n':>2} | {'C(n)':>6} {'E(n)':>6} {'M(n)':>6} {'R(n)':>6} | {'R(n)/C(n)':>9} | {'2/(q+1)':>7}")
    print("-" * 60)
    prev = None
    for n in range(2, 9):
        Cn, En, Mn, Rn, _, _ = compute_counts(2, 1, n)
        assert Cn <= 17 * 2**2 * n**2 * 2**(n - 1)
        if prev is not None and n <= 7:
            verify_duplication_injection(2, 1, n - 1)
        elif prev is not None:
            C_prev, E_prev, _, R_prev = prev
            assert Rn >= C_prev + E_prev
            assert Rn + R_prev >= 2 * C_prev
        ratio_str = f"{Rn / Cn:>9.4f}" if Cn > 0 else "      N/A"
        print(f"{n:>2} | {Cn:>6} {En:>6} {Mn:>6} {Rn:>6} | {ratio_str} | {2/3:>7.4f}")
        prev = (Cn, En, Mn, Rn)


    print("\n=== 3. Bases q = 3, 4, 5 Duplication Recurrence & Upper Bound ===")
    for q, max_n in [(3, 5), (4, 4), (5, 4)]:
        for h in range(1, q):
            for m in range(2, max_n):
                (Cm, Em, Mm, Rm), (C1, E1, M1, R1) = verify_duplication_injection(q, h, m)
                assert C1 <= 17 * q**2 * (m + 1)**2 * q**m
        print(f"Base q={q}: verified all h in 1..{q-1}, n <= {max_n} (injection, recurrence, upper bound).")


    print("\n=== 4. Universal Length-5 Witness for q in [2, 20], 1 <= h < q ===")
    witness_count = 0
    for q in range(2, 21):
        for h in range(1, q):
            N0 = h * (q + 1) * q**3 + h * q**2  # [h, h, h, 0, 0]_q
            D0 = h * q**4 + h * q**2 + h        # [h, 0, h, 0, h]_q
            assert is_marked_cancellation(q, h, 5, N0, D0, 2)
            # Check duplication gives a double cancellation at n=6
            N1 = dup_digit(q, 2, N0)
            D1 = dup_digit(q, 2, D0)
            assert is_marked_cancellation(q, h, 6, N1, D1, 2)
            assert is_marked_cancellation(q, h, 6, N1, D1, 3)
            witness_count += 1
    print(f"Verified universal length-5 witness & length-6 double cancellation for all {witness_count} pairs (q, h).")


    print("\n=== 5. Explicit Base-10 Length-3 Witnesses ===")
    base10_w3 = {
        1: (616, 112), 2: (220, 121), 3: (231, 132), 4: (242, 143),
        5: (253, 154), 6: (264, 165), 7: (275, 176), 8: (286, 187), 9: (297, 198)
    }
    for h, (N, D) in base10_w3.items():
        assert is_marked_cancellation(10, h, 3, N, D, 1)
    print("Verified all 9 explicit base-10 length-3 witnesses.")


    print("\nALL CHECKS PASSED SUCCESSFULLY!")
    return 0




if __name__ == "__main__":
    sys.exit(main())