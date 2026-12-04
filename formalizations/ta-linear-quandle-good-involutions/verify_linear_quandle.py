#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for:
  Complete Resolution of Lực Ta's Conjecture 5.13 and Full Classification
  of Good Involutions of Linear Quandles Λ_{m, k}
  (Lực Ta, Communications in Algebra 2026, DOI 10.1080/00927872.2026.2643415;
   arXiv:2508.16772v1 [math.GT], 22 Aug 2025).

Verifies:
  1. Direct raw-axiom enumeration of Good(Λ_{4n, 2n-1}) for odd n in {3, 5, 7, 9, 11}
     (Conjecture 5.13: exact count = 10) and even n in {2, 4, 6} (Remark 5.14: exact count = 4).
  2. Orbit-structure correction: Λ_{4n, 2n-1} (n odd) has exactly 4 connected components
     (the residue classes mod 4), each of size n (not 2n components of size 2).
  3. Fundamental dichotomy gcd(d, m/d) in {1, 2} for all 1 <= m <= 200 and all k with k^2 ≡ 1 (mod m).
  4. Master closed-form formula vs. raw-axiom enumeration on small (m, k) (including non-kei cases).
  5. Exact agreement with all 27 rows of Table 2 (3 <= m <= 29) in Ta (2025/2026), up to 42,406,158.
  6. Recurrence W(n, g) vs. closed-form factorial sum for 0 <= n <= 15, g in {1, 2, 3}.
"""

from math import gcd, factorial
from itertools import product


def W_rec(n: int, g: int) -> int:
    if n == 0:
        return 1
    if n == 1:
        return g
    a, b = 1, g
    for m in range(n - 1):
        a, b = b, g * b + (m + 1) * g * a
    return b


def W_sum(n: int, g: int) -> int:
    total = 0
    for i in range(n // 2 + 1):
        denom = factorial(n - 2 * i) * factorial(i) * (2 ** i)
        assert factorial(n) % denom == 0
        total += (factorial(n) // denom) * (g ** (n - i))
    return total


def master_count(m: int, k: int) -> int:
    if (k * k - 1) % m != 0:
        return 0
    d = gcd(abs(k - 1), m)
    q = m // d
    g = gcd(d, q)
    assert g in (1, 2), f"Unexpected gcd(d, q) = {g} for m={m}, k={k}"
    if g == 1:
        return W_rec(d, 1)
    else:
        return W_rec(d // 2, 2) ** 2


def is_good_involution_raw(m: int, k: int, rho: list) -> bool:
    """Check all four raw quandle good-involution axioms directly on Z/mZ."""
    for x in range(m):
        if rho[rho[x]] != x:
            return False
    for x in range(m):
        for y in range(m):
            sy_x = (k * x + (1 - k) * y) % m
            if rho[sy_x] != (k * rho[x] + (1 - k) * y) % m:
                return False
            if (k * sy_x + (1 - k) * rho[y]) % m != x:
                return False
            srhoy_x = (k * x + (1 - k) * rho[y]) % m
            if (k * srhoy_x + (1 - k) * y) % m != x:
                return False
    return True


def orbits_of_linear_quandle(m: int, k: int) -> list:
    """Compute connected components (orbits of <s_y : y in Z/mZ>) by BFS."""
    visited = [False] * m
    comps = []
    for start in range(m):
        if not visited[start]:
            comp = []
            stack = [start]
            visited[start] = True
            while stack:
                u = stack.pop()
                comp.append(u)
                for y in range(m):
                    v = (k * u + (1 - k) * y) % m
                    if not visited[v]:
                        visited[v] = True
                        stack.append(v)
            comps.append(sorted(comp))
    return comps


def count_good_via_orbits_and_raw_check(m: int, k: int) -> int:
    """Enumerate all orbit-constant psi: O(Λ_{m,k}) -> Fix(phi_k) and check all raw axioms."""
    if (k * k - 1) % m != 0:
        return 0
    comps = orbits_of_linear_quandle(m, k)
    d = gcd(abs(k - 1), m)
    q = m // d
    assert len(comps) == d, f"Expected {d} orbits, got {len(comps)}"
    fix = [j * q for j in range(d)]
    # Map each element to its component index
    comp_id = [0] * m
    for idx, c in enumerate(comps):
        for x in c:
            comp_id[x] = idx
    count = 0
    for vals in product(fix, repeat=d):
        rho = [(vals[comp_id[x]] - k * x) % m for x in range(m)]
        if is_good_involution_raw(m, k, rho):
            count += 1
    return count


def main():
    print("[1/6] Checking W_rec(n, g) == W_sum(n, g) for 0 <= n <= 15, g in {1, 2, 3}...")
    for g in (1, 2, 3):
        for n in range(16):
            r1 = W_rec(n, g)
            r2 = W_sum(n, g)
            assert r1 == r2, f"Mismatch at n={n}, g={g}: {r1} vs {r2}"
    assert W_rec(4, 1) == 10
    print("  PASS: W_rec == W_sum (and W(4, 1) = 10).")

    print("[2/6] Checking fundamental dichotomy gcd(d, m/d) in {1, 2} for all 1 <= m <= 200...")
    kei_pairs = 0
    for m in range(1, 201):
        for k in range(m):
            if (k * k - 1) % m == 0:
                kei_pairs += 1
                d = gcd(abs(k - 1), m)
                q = m // d
                g = gcd(d, q)
                assert g in (1, 2)
    print(f"  PASS: All {kei_pairs} linear kei pairs (1 <= m <= 200) satisfy gcd(d, m/d) in {{1, 2}}.")

    print("[3/6] Checking Conjecture 5.13 (odd n) & Remark 5.14 (even n) + Orbit Correction...")
    for n in (3, 5, 7, 9, 11):
        m, k = 4 * n, 2 * n - 1
        comps = orbits_of_linear_quandle(m, k)
        assert len(comps) == 4, f"Expected 4 orbits for n={n}, got {len(comps)}"
        assert all(len(c) == n for c in comps)
        assert [c[0] for c in comps] == [0, 1, 2, 3]
        cnt = count_good_via_orbits_and_raw_check(m, k)
        assert cnt == 10 and master_count(m, k) == 10
    for n in (2, 4, 6):
        m, k = 4 * n, 2 * n - 1
        cnt = count_good_via_orbits_and_raw_check(m, k)
        assert cnt == 4 and master_count(m, k) == 4
    print("  PASS: Conjecture 5.13 (= 10, 4 orbits of size n) and Remark 5.14 (= 4) verified.")

    print("[4/6] Checking direct raw-axiom enumeration for all (m, k) with 1 <= m <= 12 (d <= 6)...")
    checked = 0
    for m in range(1, 13):
        for k in range(m):
            if (k * k - 1) % m == 0:
                d = gcd(abs(k - 1), m)
                if d <= 6:
                    bf = count_good_via_orbits_and_raw_check(m, k)
                    mc = master_count(m, k)
                    assert bf == mc, f"Mismatch at ({m}, {k}): raw={bf}, master={mc}"
                    checked += 1
    # Also exhaustively verify ALL m^m functions for m = 3, 4, 5 (including non-kei k)
    for m in (3, 4, 5):
        for k in range(m):
            raw_total = 0
            for rho_tup in product(range(m), repeat=m):
                if is_good_involution_raw(m, k, list(rho_tup)):
                    raw_total += 1
            mc = master_count(m, k)
            assert raw_total == mc, f"Full m^m mismatch at ({m}, {k}): raw={raw_total}, master={mc}"
    print(f"  PASS: {checked} kei pairs (1 <= m <= 12) and full m^m scan (m=3,4,5) match master formula.")

    print("[5/6] Checking exact match against ALL 27 rows of Table 2 (3 <= m <= 29) in Ta (2025/2026)...")
    table2_paper = {
        3: 1, 4: 4, 5: 1, 6: 2, 7: 1, 8: 44, 9: 1, 10: 2, 11: 1, 12: 414,
        13: 1, 14: 2, 15: 31, 16: 5784, 17: 1, 18: 2, 19: 1, 20: 97358,
        21: 237, 22: 2, 23: 1, 24: 1917064, 25: 1, 26: 2, 27: 1, 28: 42406158, 29: 1,
    }
    for m, expected in table2_paper.items():
        # Table 2 sums over nontrivial linear quandles: 2 <= k <= m - 1 with k^2 ≡ 1 (mod m)
        got = sum(master_count(m, k) for k in range(2, m) if (k * k - 1) % m == 0)
        assert got == expected, f"Table 2 mismatch at m={m}: got {got}, expected {expected}"
    print("  PASS: All 27 rows of Table 2 (up to 42,406,158 at m=28) match identically.")

    print("[6/6] Explicitly listing all 10 good involutions of Λ_{12, 5} (n = 3)...")
    m, k = 12, 5
    d, q = 4, 3
    good_list = []
    for f in product(range(d), repeat=d):
        rho = [(f[x % d] * q - k * x) % m for x in range(m)]
        if is_good_involution_raw(m, k, rho):
            sigma = tuple((f[r] * q - r) % d for r in range(d))
            good_list.append((f, sigma, rho))
    assert len(good_list) == 10
    for idx, (f, sigma, rho) in enumerate(good_list, 1):
        print(f"  #{idx:2d}: f={f}, sigma={sigma}, rho={rho}")
    print("\nALL VERIFICATION CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
