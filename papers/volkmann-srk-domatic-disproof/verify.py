#!/usr/bin/env python3
"""
Independent zero-dependency verification script for the complete disproof of
Lutz Volkmann (2016), Conjecture 3.6 ("The signed Roman k-domatic number of
digraphs", Australas. J. Combin. 64(3):444-457).

Verifies:
1. For every k in 2..25, the explicit (2k-2)-regular simple digraph D_k of order
   n = 4k - 2 satisfies:
     - D_k is simple and (2k-2)-regular (in-degree = out-degree = 2k - 2 >= k - 1),
     - D_k^c (complement) is simple and (2k-1)-regular (>= k - 1),
     - F_k is a valid signed Roman k-dominating family on D_k of size 2k - 1,
     - G_k is a valid signed Roman k-dominating family on D_k^c of size 2k,
     - Hence d_{sR}^k(D_k) = 2k - 1, d_{sR}^k(D_k^c) = 2k, and
       d_{sR}^k(D_k) + d_{sR}^k(D_k^c) = 4k - 1 = n + 1 > n.
2. Minimality for k = 2: checks exhaustively that no regular digraph of order
   n < 6 with delta, delta_bar >= 1 can achieve d_{sR}^2(D) + d_{sR}^2(D^c) = n + 1.
"""

import sys


def verify_counterexample(k: int) -> None:
    assert k >= 2
    m = 2 * k - 1
    n = 4 * k - 2
    delta = 2 * k - 2
    dbar = 2 * k - 1
    assert delta >= k - 1 and dbar >= k - 1
    assert delta + dbar + 1 == n

    u0, w0 = 0, 1
    a = lambda j: 2 + 4 * j
    abar = lambda j: 2 + 4 * j + 1
    b = lambda j: 2 + 4 * j + 2
    bbar = lambda j: 2 + 4 * j + 3

    # Build in-neighborhoods N_D^-(v)
    in_nbhd = [None] * n
    in_nbhd[u0] = sorted([a(j) for j in range(k - 1)] + [b(j) for j in range(k - 1)])
    in_nbhd[w0] = sorted([a(j) for j in range(k - 1)] + [b(j) for j in range(k - 1)])

    for r in range(k - 1):
        nb_a = [w0, bbar(r)]
        nb_abar = [w0, bbar(r)]
        nb_b = [u0, abar(r)]
        nb_bbar = [u0, abar(r)]
        for j in range(k - 1):
            if j != r:
                nb_a.extend([a(j), b(j)])
                nb_abar.extend([abar(j), bbar(j)])
                nb_b.extend([a(j), b(j)])
                nb_bbar.extend([abar(j), bbar(j)])
        in_nbhd[a(r)] = sorted(nb_a)
        in_nbhd[abar(r)] = sorted(nb_abar)
        in_nbhd[b(r)] = sorted(nb_b)
        in_nbhd[bbar(r)] = sorted(nb_bbar)

    # 1. Verify D_k is simple and (2k-2)-regular
    for v in range(n):
        assert v not in in_nbhd[v], f"Self-loop at {v}"
        assert len(set(in_nbhd[v])) == len(in_nbhd[v]) == delta, f"In-degree error at {v}"
    for u in range(n):
        outdeg = sum(1 for v in range(n) if u in in_nbhd[v])
        assert outdeg == delta, f"Out-degree error at {u}: {outdeg} != {delta}"

    # Build complement D_k^c
    in_nbhd_comp = [[u for u in range(n) if u != v and u not in in_nbhd[v]] for v in range(n)]
    for v in range(n):
        assert v not in in_nbhd_comp[v]
        assert len(in_nbhd_comp[v]) == dbar
    for u in range(n):
        outdeg = sum(1 for v in range(n) if u in in_nbhd_comp[v])
        assert outdeg == dbar

    # 2. Verify SRkD family F_k of size 2k - 1 on D_k
    cls = [0] * n
    cls[u0] = cls[w0] = 0
    for j in range(k - 1):
        cls[a(j)] = cls[abar(j)] = 1 + 2 * j
        cls[b(j)] = cls[bbar(j)] = 2 + 2 * j

    base = [-1] * (k - 1) + [1] + [2] * (k - 1)
    F = [tuple(base[(cls[v] + i) % m] for v in range(n)) for i in range(m)]

    assert len(set(F)) == m, "F_k functions are not pairwise distinct"
    for f in F:
        assert all(x in (-1, 1, 2) for x in f)
        for v in range(n):
            closed_sum = f[v] + sum(f[u] for u in in_nbhd[v])
            assert closed_sum >= k and closed_sum == k
            if f[v] == -1:
                assert any(f[u] == 2 for u in in_nbhd[v]), f"Roman condition failed in D_k at {v}"
    for v in range(n):
        assert sum(f[v] for f in F) <= k and sum(f[v] for f in F) == k

    # 3. Verify SRkD family G_k of size 2k on D_k^c
    def vec(t: int, sign: int, i: int) -> int:
        if t == 0:
            val = -1 if i < k else 2
        else:
            j = t - 1
            if i < k:
                val = 2 if i == j else -1
            else:
                val = -1 if i == k + j else 2
        return val if sign == 1 else (1 - val)

    vtype = [None] * n
    vtype[u0] = (0, 1)
    vtype[w0] = (0, -1)
    for j in range(k - 1):
        vtype[a(j)] = (j + 1, 1)
        vtype[abar(j)] = (0, -1)
        vtype[b(j)] = (j + 1, -1)
        vtype[bbar(j)] = (0, 1)

    G = [tuple(vec(vtype[v][0], vtype[v][1], i) for v in range(n)) for i in range(2 * k)]

    assert len(set(G)) == 2 * k, "G_k functions are not pairwise distinct"
    for g in G:
        assert all(x in (-1, 1, 2) for x in g)
        for v in range(n):
            closed_sum = g[v] + sum(g[u] for u in in_nbhd_comp[v])
            assert closed_sum >= k and closed_sum == k
            if g[v] == -1:
                assert any(g[u] == 2 for u in in_nbhd_comp[v]), f"Roman condition failed in D_k^c at {v}"
    for v in range(n):
        assert sum(g[v] for g in G) <= k and sum(g[v] for g in G) == k


def verify_minimality_k2() -> None:
    # For k = 2, check all (n, delta, dbar) with 3 <= n < 6 and delta, dbar >= 1, delta + dbar + 1 = n
    # Necessary condition from Volkmann Theorem 2.8: (delta + 1) | 2n and (dbar + 1) | 2n.
    surviving = []
    for n in range(3, 6):
        for delta in range(1, n - 1):
            dbar = n - 1 - delta
            if dbar >= 1 and (2 * n) % (delta + 1) == 0 and (2 * n) % (dbar + 1) == 0:
                surviving.append((n, delta, dbar))
    assert surviving == [(3, 1, 1)], f"Unexpected surviving triples: {surviving}"
    # On n = 3, delta = 1, the unique 1-regular simple digraph is the directed 3-cycle C_3.
    # Exhaustively check all functions f: {0,1,2} -> {-1,1,2}:
    from itertools import product
    adj_c3 = [[2], [0], [1]]
    sr2dfs = []
    for f in product([-1, 1, 2], repeat=3):
        ok = True
        for v in range(3):
            if f[v] + sum(f[u] for u in adj_c3[v]) < 2:
                ok = False
                break
            if f[v] == -1 and not any(f[u] == 2 for u in adj_c3[v]):
                ok = False
                break
        if ok:
            sr2dfs.append(f)
    # Check no 2 distinct SR2DFs have pointwise sum <= 2
    for i in range(len(sr2dfs)):
        for j in range(i + 1, len(sr2dfs)):
            assert not all(sr2dfs[i][v] + sr2dfs[j][v] <= 2 for v in range(3))
    print("Minimality for k=2 VERIFIED: no regular counterexample exists for n < 6 (n=6 is minimum).")


def main() -> int:
    for k in range(2, 26):
        verify_counterexample(k)
    print("Counterexample family D_k VERIFIED for all k = 2..25 (n = 6..98).")
    verify_minimality_k2()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
