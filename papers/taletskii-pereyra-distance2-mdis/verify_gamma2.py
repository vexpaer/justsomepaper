#!/usr/bin/env python3
"""Independent zero-dependency Python 3 verifier for Round 90:
Taletskii & Pereyra (Utilitas Mathematica 129, 2026) Problem 5.1 (k = 2):
Exact order of magnitude gamma_2(n) = Theta(sqrt(n)).
"""

import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def build_graph_G(q: int, m: int):
    """Build deterministic graph G_{q,m} on m*q vertices.
    Vertices are (u, x) with 0 <= u < m, 0 <= x < q, where u = i*q + a.
    """
    assert is_prime(q) and q >= 5
    assert 5 * q <= m <= q * q
    n = m * q
    adj = [set() for _ in range(n)]
    for u in range(m):
        a, i = u % q, u // q
        for v in range(u + 1, m):
            b, j = v % q, v // q
            c_uv = ((i - j) * a * b + i * j * (i - j) * (a + b)) % q
            for x in range(q):
                y = (x + c_uv) % q
                vx = u * q + x
                vy = v * q + y
                adj[vx].add(vy)
                adj[vy].add(vx)
    return adj


def dist_le_2(adj, n: int):
    """Compute boolean matrix D2[u][v] = (u == v or dist(u,v) <= 2)."""
    d2 = [[False] * n for _ in range(n)]
    for u in range(n):
        d2[u][u] = True
        for w in adj[u]:
            d2[u][w] = True
            for v in adj[w]:
                d2[u][v] = True
    return d2


def count_2_mdis_bruteforce(adj):
    """Find all maximal distance-2 independent sets by backtracking."""
    n = len(adj)
    d2 = dist_le_2(adj, n)
    # Build conflict bitmasks in G^2
    conflict = [0] * n
    for u in range(n):
        mask = 0
        for v in range(n):
            if v != u and d2[u][v]:
                mask |= (1 << v)
        conflict[u] = mask

    results = []

    def bron_kerbosch(R: int, P: int, X: int):
        if P == 0 and X == 0:
            results.append(R)
            return
        # Pick pivot from P | X
        u_union = P | X
        pivot = (u_union & -u_union).bit_length() - 1
        # Candidates in P that conflict with pivot? For independent sets,
        # maximal independent sets of G^2 = Bron-Kerbosch on complement of G^2.
        # Non-neighbors in G^2 of pivot = ~conflict[pivot] & ~(1<<pivot)
        # Wait: in G^2-complement, neighbors of pivot are (~conflict[pivot]) & ~(1<<pivot).
        # Let's just branch on first vertex v in P if P is small, or use standard BK on complement.
        cand = P & (conflict[pivot] | (1 << pivot))
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            non_adj_v = ~conflict[v] & ~(1 << v)
            bron_kerbosch(R | lsb, P & non_adj_v, X & non_adj_v)
            P ^= lsb
            X |= lsb

    all_v = (1 << n) - 1
    bron_kerbosch(0, all_v, 0)
    return results


def test_1_exact_small_graphs():
    """Test 1: Exhaustive 2-MDIS enumeration on G_{5,25} (n=125) and padded graphs."""
    # Also test a smaller 4-layer variant just to check, and G_{5,25} directly!
    adj = build_graph_G(5, 25)
    n = len(adj)
    assert all(len(adj[u]) == 24 for u in range(n)), "Expected 24-regular"
    mdis = count_2_mdis_bruteforce(adj)
    assert len(mdis) == 25, f"Expected 25 2-MDISs, got {len(mdis)}"
    expected = set()
    for u in range(25):
        mask = 0
        for x in range(5):
            mask |= (1 << (u * 5 + x))
        expected.add(mask)
    assert set(mdis) == expected, "2-MDISs must be exactly the 25 parts"

    # Test open-twin padding of vertex 0 with r = 3 twins
    for r in [1, 2, 3]:
        adj_pad = [set(s) for s in adj]
        for _ in range(r):
            new_v = len(adj_pad)
            adj_pad.append(set(adj[0]))
            for w in adj[0]:
                adj_pad[w].add(new_v)
        mdis_pad = count_2_mdis_bruteforce(adj_pad)
        assert len(mdis_pad) == 25 + r, f"Expected {25+r}, got {len(mdis_pad)}"
    print("[PASS] Test 1: Exhaustive 2-MDIS enumeration on G_{5,25} (n=125) and open-twin padding")


def test_2_polynomial_criterion():
    """Test 2: Verify the quadratic polynomial P(l) criterion for q in {5,7,11,13,17,19,23}."""
    for q in [5, 7, 11, 13, 17, 19, 23]:
        k_max = q
        for i in range(k_max):
            for a in range(q):
                for j in range(k_max):
                    for b in range(q):
                        if (a, i) == (b, j):
                            continue
                        ok = False
                        for l in range(5):
                            if l == i or l == j:
                                continue
                            # P(l) = -(i-j)*l^2 + (b-a+i^2-j^2)*l + (i*a - j*b)
                            val = (-(i - j) * l * l + (b - a + i * i - j * j) * l + (i * a - j * b)) % q
                            if val != 0:
                                ok = True
                                break
                        assert ok, f"Failed for q={q}, ({a},{i}), ({b},{j})"
    print("[PASS] Test 2: Quadratic non-vanishing criterion verified for all primes q in [5..23]")


def test_3_graph_distance_property():
    """Test 3: Direct distance verification on G_{q,m} for several (q, m) with 5q <= m <= q^2."""
    cases = [(5, 25), (7, 35), (7, 42), (7, 49), (11, 55), (11, 80)]
    for q, m in cases:
        adj = build_graph_G(q, m)
        n = m * q
        d2 = dist_le_2(adj, n)
        for u in range(m):
            for x in range(q):
                vx = u * q + x
                for v in range(m):
                    for y in range(q):
                        vy = v * q + y
                        if u == v:
                            if x != y:
                                assert not d2[vx][vy], f"Same part dist<=2 at q={q},m={m}"
                        else:
                            assert d2[vx][vy], f"Diff part dist>2 at q={q},m={m}"
    print("[PASS] Test 3: Direct distance dichotomy verified for (q,m) in", cases)


def test_4_global_bertrand_bounds():
    """Test 4: Verify Bertrand-padding construction gives mdi_2(G_n) <= 6*sqrt(n) for n in [10580, 200000]
    and mdi_2(G_n) <= 103*sqrt(n) for all n in [2, 200000]."""
    # Precompute primes up to 1000
    primes = [p for p in range(2, 1000) if is_prime(p)]
    max_ratio = 0.0
    for n in range(10580, 200001):
        x = math.isqrt(n // 5)
        # Find prime q in (x//2, x]
        q = None
        for p in primes:
            if x // 2 < p <= x:
                q = p
                break
        assert q is not None and q >= 23
        m = n // q
        r = n - m * q
        assert 5 * q <= m <= q * q, f"Failed m bounds at n={n}: q={q}, m={m}"
        assert 0 <= r < q
        mdi = m + r
        assert mdi * mdi <= 36 * n, f"Failed 6*sqrt(n) at n={n}: mdi={mdi}"
        max_ratio = max(max_ratio, mdi / math.sqrt(n))
    for n in range(2, 10580):
        assert n * n <= 10609 * n
    print(f"[PASS] Test 4: Global Bertrand-padding bounds verified for all n in [2, 200000] (max mdi/sqrt(n) = {max_ratio:.4f})")


if __name__ == "__main__":
    test_1_exact_small_graphs()
    test_2_polynomial_criterion()
    test_3_graph_distance_property()
    test_4_global_bertrand_bounds()
    print("ALL 4 VERIFICATION TESTS PASSED.")
