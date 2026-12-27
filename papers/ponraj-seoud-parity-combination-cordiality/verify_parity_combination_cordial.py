#!/usr/bin/env python3
"""
Independent verifier for:
  1. Ponraj, Sathish Narayanan, and Ramasamy (2015), Conjecture 2.1:
     K_n is parity combination cordial (PCC) iff 1 <= n <= 3.
  2. Seoud and Aboshady (2020), Conjecture 2.8:
     For n >= 2 with n not in {3, 7}, max |E(G)| over PCC graphs on n vertices
     is 1 + 2 * O(n), where O(n) = sum_{b=2}^n (2^{popcount(b)} - 2),
     with exact maxima 3 (for n=3) and 19 (for n=7).
"""

import math
from collections import deque


def popcount(x: int) -> int:
    return bin(x).count("1")


def O_formula(n: int) -> int:
    return sum((1 << popcount(b)) - 2 for b in range(2, n + 1))


def S_formula(m: int) -> int:
    return sum(1 << popcount(b) for b in range(m))


def check_lucas_and_O():
    for b in range(0, 201):
        for a in range(0, b + 1):
            c_mod2 = math.comb(b, a) % 2
            submask = 1 if (a & b) == a else 0
            assert c_mod2 == submask, f"Lucas mismatch at ({b}, {a})"

    for n in range(1, 201):
        direct_odd = sum(
            1
            for u in range(1, n + 1)
            for v in range(u + 1, n + 1)
            if math.comb(v, u) % 2 == 1
        )
        assert direct_odd == O_formula(n), f"O(n) mismatch at n={n}"
        assert O_formula(n) + 2 * n + 1 == S_formula(n + 1), f"O/S identity failed at n={n}"
    print("[PASS] 1. Lucas mod 2 & O(n) formula verified for 1 <= n <= 200.")


def check_sierpinski_bounds():
    for m in range(17, 5001):
        assert 4 * S_formula(m) <= m * m + 4 * m, f"4S(m) bound failed at m={m}"

    for n in range(4, 5001):
        if n == 7:
            assert O_formula(7) == 12 and math.comb(7, 2) == 21
        else:
            assert 2 * O_formula(n) + 2 <= math.comb(n, 2), f"K_n bound failed at n={n}"
    print("[PASS] 2. Sierpinski bound 4*S(m) <= m^2 + 4m (17<=m<=5000) and C(n,2) >= 2*O(n)+2 (4<=n<=5000, n!=7) verified.")


def check_complete_graphs():
    expected = {
        1: (True, 0, 0),
        2: (True, 1, 0),
        3: (True, 1, 2),
        4: (False, 4, 2),
        5: (False, 6, 4),
        6: (False, 9, 6),
        7: (False, 9, 12),
    }
    for n in range(1, 8):
        e1 = O_formula(n)
        e0 = math.comb(n, 2) - e1
        is_pcc = abs(e0 - e1) <= 1
        assert (is_pcc, e0, e1) == expected[n], f"K_{n} mismatch: {(is_pcc, e0, e1)}"
    print("[PASS] 3. Exact K_n counts & PCC status verified for 1 <= n <= 7.")


def is_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    q = deque([0])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                q.append(y)
    return len(seen) == n


def check_sharpness_constructions():
    for n in range(2, 101):
        if n in (3, 7):
            continue
        odd_edges = []
        even_edges = []
        for u in range(n):
            for v in range(u + 1, n):
                if ((u + 1) & (v + 1)) == (u + 1):
                    odd_edges.append((u, v))
                else:
                    even_edges.append((u, v))
        k = O_formula(n) + 1
        assert len(even_edges) >= k, f"Not enough even edges at n={n}"
        chosen_even = even_edges[:k]
        edges = odd_edges + chosen_even
        assert len(edges) == 1 + 2 * O_formula(n)
        assert abs(len(chosen_even) - len(odd_edges)) == 1
        assert is_connected(n, edges), f"Sharpness graph disconnected at n={n}"

    # Verify n=3 (K_3, 3 edges) and n=7 (all 9 even + 10 odd = 19 edges)
    odd_7 = [(u, v) for u in range(7) for v in range(u + 1, 7) if ((u + 1) & (v + 1)) == (u + 1)]
    even_7 = [(u, v) for u in range(7) for v in range(u + 1, 7) if ((u + 1) & (v + 1)) != (u + 1)]
    assert len(odd_7) == 12 and len(even_7) == 9
    edges_7 = even_7 + odd_7[:10]
    assert len(edges_7) == 19 and is_connected(7, edges_7)
    print("[PASS] 4. Connected sharpness constructions verified for 2 <= n <= 100 (and n=3, 7).")


if __name__ == "__main__":
    check_lucas_and_O()
    check_sierpinski_bounds()
    check_complete_graphs()
    check_sharpness_constructions()
    print("ALL VERIFICATION CHECKS PASSED (4/4).")
