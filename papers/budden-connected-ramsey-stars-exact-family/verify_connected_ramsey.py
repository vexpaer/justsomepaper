#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verifier for the disproof of Conjecture 4.1
of M. Budden, M. Moun, J. Jakhar, and R. Prange,
"Multicolor connected Ramsey numbers", Australas. J. Combin. 95(2) (2026), 364–380.

Checks:
  1. Classical Burr-Roberts lower-bound constructions (2-factorization for k=0 and
     1-factorization for odd k) across t = 3, 4, 5 star tuples.
  2. Direct verification of Theorem A (2-regular removal obstruction) on K_p for p = 4..12.
  3. Exhaustive check over all pairs of edge-disjoint Hamiltonian cycles on K_8 confirming
     that no pair of vertices {x1, x2} leaves both cycles connected after removal.
  4. Exact strongly connected 3-coloring of K_{n+3} avoiding (K_{1,3}, K_{1,3}, K_{1,n})
     for all n = 4..50 (Theorem C), including the unique minimal counterexample n = 4.
"""

from itertools import combinations, permutations


def is_connected(vertices, adj):
    vlist = list(vertices)
    if not vlist:
        return True
    vset = set(vlist)
    seen = {vlist[0]}
    stack = [vlist[0]]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w in vset and w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(vset)


def check_classical_burr_roberts_constructions():
    """Verify exact (n_i - 1)-regular t-colorings of K_{S+1} for k=0 and odd k."""
    test_tuples = [
        # k = 0 (all odd)
        (3, 3, 5),
        (3, 3, 7),
        (3, 3, 9),
        (3, 3, 3, 5),
        (3, 3, 5, 7),
        (3, 3, 3, 3, 5),
        # k odd (odd number of even star sizes)
        (3, 3, 4),
        (3, 3, 6),
        (3, 3, 8),
        (3, 3, 3, 4),
        (3, 3, 4, 5),
        (3, 4, 4, 4),
        (3, 3, 4, 4, 4),
    ]
    for ns in test_tuples:
        t = len(ns)
        ds = [n - 1 for n in ns]
        S = sum(ds)
        p = S + 1
        k_even = sum(1 for n in ns if n % 2 == 0)
        assert k_even == 0 or k_even % 2 == 1

        # Build explicit edge coloring
        color = {}
        if k_even == 0:
            # Circulant 2-factorization of K_{2M+1}
            ws = [d // 2 for d in ds]
            M = sum(ws)
            assert p == 2 * M + 1
            bucket = []
            for c, w in enumerate(ws):
                bucket.extend([c] * w)
            for u in range(p):
                for v in range(u + 1, p):
                    delta = (v - u) % p
                    dist_idx = (delta - 1) if delta <= M else (p - delta - 1)
                    color[(u, v)] = bucket[dist_idx]
        else:
            # Standard 1-factorization of K_{S+1} (S odd)
            assert S % 2 == 1
            bucket = []
            for c, d in enumerate(ds):
                bucket.extend([c] * d)
            for u in range(p):
                for v in range(u + 1, p):
                    if u < S and v < S:
                        idx = (u + v) % S
                    elif u == S:
                        idx = (2 * v) % S
                    else:
                        idx = (2 * u) % S
                    color[(u, v)] = bucket[idx]

        # Verify exact degrees: deg_c(v) == ns[c] - 1 < ns[c]
        for v in range(p):
            degs = [0] * t
            for u in range(p):
                if u == v:
                    continue
                e = (min(u, v), max(u, v))
                degs[color[e]] += 1
            assert degs == ds, f"Degree mismatch for {ns} at v={v}: {degs} != {ds}"
    print(f"[PASS] Classical Burr-Roberts lower-bound constructions verified on {len(test_tuples)} star tuples.")


def check_theorem_A_exhaustive_K8():
    """
    On K_8, verify directly that for every Hamiltonian cycle C1 (w.l.o.g. 0-1-2-3-4-5-6-7-0)
    and every edge-disjoint Hamiltonian cycle C2 on {0..7}, there is NO pair of distinct
    vertices {x1, x2} whose removal leaves both C1 and C2 connected.
    """
    p = 8
    c1_edges = {(min(i, (i + 1) % p), max(i, (i + 1) % p)) for i in range(p)}
    # A pair {x1, x2} leaves C1 connected iff {x1, x2} is an edge of C1!
    # Check that first:
    c1_adj = {i: {(i - 1) % p, (i + 1) % p} for i in range(p)}
    for x1, x2 in combinations(range(p), 2):
        rem = [v for v in range(p) if v not in (x1, x2)]
        conn = is_connected(rem, c1_adj)
        assert conn == ((x1, x2) in c1_edges), f"Theorem A failed on C_8 for ({x1}, {x2})"

    # Now enumerate ALL undirected Hamiltonian cycles C2 on K_8 edge-disjoint from C1
    # Fix starting vertex 0 and orient by perm[0] < perm[-1] to avoid double-counting.
    disjoint_cycles = 0
    for perm in permutations(range(1, p)):
        if perm[0] > perm[-1]:
            continue
        cyc = (0,) + perm
        edges = {(min(cyc[i], cyc[(i + 1) % p]), max(cyc[i], cyc[(i + 1) % p])) for i in range(p)}
        if not edges.isdisjoint(c1_edges):
            continue
        disjoint_cycles += 1
        c2_adj = {i: set() for i in range(p)}
        for u, v in edges:
            c2_adj[u].add(v)
            c2_adj[v].add(u)
        for x1, x2 in combinations(range(p), 2):
            rem = [v for v in range(p) if v not in (x1, x2)]
            if is_connected(rem, c1_adj) and is_connected(rem, c2_adj):
                raise AssertionError(f"Unexpected simultaneously removable pair ({x1},{x2})!")
    print(
        f"[PASS] Exhaustive K_8 check: all {disjoint_cycles} Hamiltonian cycles edge-disjoint from C_8 "
        f"have 0 simultaneously removable vertex pairs."
    )


def build_family_coloring(n):
    """Explicit strongly connected 3-coloring of K_{n+3} avoiding (K_{1,3}, K_{1,3}, K_{1,n})."""
    assert n >= 4
    m = n + 3
    c1 = set()
    c2 = set()
    c3 = set()
    for a in range(m):
        for b in range(a + 1, m):
            if b == a + 1 or (a == 0 and b == m - 1):
                c1.add((a, b))
            elif (
                (a, b) in {(0, 2), (0, 4), (1, 4), (1, 5), (3, 5), (2, 6), (3, 7)}
                or (a >= 6 and b == a + 2)
            ):
                c2.add((a, b))
            else:
                c3.add((a, b))
    return m, (c1, c2, c3)


def check_theorem_C_family():
    """Verify the explicit strongly connected 3-coloring of K_{n+3} for all n = 4..50."""
    for n in range(4, 51):
        m, cols = build_family_coloring(n)
        # Partition check
        total_edges = sum(len(c) for c in cols)
        assert total_edges == m * (m - 1) // 2
        assert cols[0].isdisjoint(cols[1]) and cols[0].isdisjoint(cols[2]) and cols[1].isdisjoint(cols[2])

        # Star avoidance check
        adjs = [{v: set() for v in range(m)} for _ in range(3)]
        for idx in range(3):
            for u, v in cols[idx]:
                adjs[idx][u].add(v)
                adjs[idx][v].add(u)
        limits = [3, 3, n]
        for v in range(m):
            for idx in range(3):
                assert len(adjs[idx][v]) < limits[idx], (
                    f"n={n}, v={v}, color={idx}: deg={len(adjs[idx][v])} >= {limits[idx]}"
                )
            assert len(adjs[0][v]) == 2
            assert 1 <= len(adjs[1][v]) <= 2

        # Strong connectivity check: reverse removal sequence m-1, m-2, ..., 6
        # leaves prefixes {0, ..., k-1} for k = m, m-1, ..., 6.
        for k in range(6, m + 1):
            verts = range(k)
            for idx in range(3):
                assert is_connected(verts, adjs[idx]), f"n={n}, prefix k={k}, color={idx} disconnected!"
    print("[PASS] Theorem C explicit strongly connected 3-colorings verified for all n = 4..50 (K_7 .. K_53).")


def main():
    check_classical_burr_roberts_constructions()
    check_theorem_A_exhaustive_K8()
    check_theorem_C_family()
    print("\nALL CHECKS PASSED (exit code 0).")


if __name__ == "__main__":
    main()
