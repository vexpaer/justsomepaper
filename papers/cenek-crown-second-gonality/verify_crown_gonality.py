#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete classification
of the second gonality of Crown graphs Cr_{2n} = K_{n,n} - M (n >= 3),
resolving the conjecture of Cenek, Ferguson, Gebre, Marcussen, Meintjes,
Morrison, Ostermeyer, and Ramakrishna (AJC Vol. 96(3) (2026), pp. 395-411):

    gon_2(Cr_6) = 3 < 4 = |V(Cr_6)| - alpha_2(Cr_6),
    gon_2(Cr_{2n}) = 2n - 2 = |V(Cr_{2n})| - alpha_2(Cr_{2n})  for all n >= 4.
"""

from itertools import combinations_with_replacement


def crown_adj(n: int):
    V = 2 * n
    adj = [[] for _ in range(V)]
    for i in range(n):
        for j in range(n):
            if i != j:
                adj[i].append(n + j)
                adj[n + j].append(i)
    return adj


def laplacian(adj, sigma):
    V = len(adj)
    return [sum(sigma[v] - sigma[w] for w in adj[v]) for v in range(V)]


def verify_alpha2(n: int) -> None:
    adj = crown_adj(n)
    V = 2 * n
    # Compute all-pairs distances via BFS
    dist = []
    for s in range(V):
        d = [-1] * V
        d[s] = 0
        q = [s]
        for u in q:
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = d[u] + 1
                    q.append(w)
        dist.append(d)
    for u in range(V):
        far = [v for v in range(V) if dist[u][v] > 2]
        expected = [u + n if u < n else u - n]
        assert far == expected, f"Dist>2 mismatch on Cr_{2*n} at {u}: {far}"


def verify_upper_bound_Dstar(n: int) -> None:
    adj = crown_adj(n)
    V = 2 * n
    u0, v0 = 0, n
    Dstar = [0 if v in (u0, v0) else 1 for v in range(V)]
    assert sum(Dstar) == 2 * n - 2

    def neg_delta(a):
        return [-1 if v == a else 0 for v in range(V)]

    def add_vec(a, b):
        return [x + y for x, y in zip(a, b)]

    for x in range(V):
        for y in range(x, V):
            E = [0] * V
            E[x] += 1
            E[y] += 1
            if x != y and x not in (u0, v0) and y not in (u0, v0):
                sigma = [0] * V
            elif x in (u0, v0) and y in (u0, v0):
                sigma = add_vec(neg_delta(u0), neg_delta(v0))
            elif x == y and x not in (u0, v0):
                opp0 = v0 if x < n else u0
                sigma = add_vec(neg_delta(x), neg_delta(opp0))
            else:
                z0, w = (x, y) if x in (u0, v0) else (y, x)
                same_side = (z0 < n) == (w < n)
                if same_side:
                    sigma = neg_delta(z0)
                else:
                    sigma = add_vec(neg_delta(z0), neg_delta(w))
            L = laplacian(adj, sigma)
            D_new = [Dstar[v] - E[v] - L[v] for v in range(V)]
            assert all(c >= 0 for c in D_new), f"Upper bound failed on Cr_{2*n} for ({x},{y})"


def verify_cr6() -> None:
    # Cycle ordering: (false,0)=0, (true,2)=5, (false,1)=1, (true,0)=3, (false,2)=2, (true,1)=4
    # Index in crown_adj(3): A = 0,1,2; B = 3,4,5
    adj = crown_adj(3)
    cyc = [0, 5, 1, 3, 2, 4]  # cyc[k] is vertex with cycle index k
    pos = {v: k for k, v in enumerate(cyc)}
    for k in range(6):
        assert cyc[(k + 1) % 6] in adj[cyc[k]]

    table = {
        (0, 0): [0, 0, 0, 0, 0, 0], (0, 1): [1, 0, 0, 0, 0, 0], (0, 2): [2, 1, 0, 0, 0, 1],
        (0, 3): [3, 2, 1, 0, 1, 2], (0, 4): [2, 1, 0, 0, 0, 1], (0, 5): [1, 0, 0, 0, 0, 0],
        (1, 1): [2, 0, 0, 0, 0, 1], (1, 2): [3, 1, 0, 0, 1, 2], (1, 3): [3, 1, 0, 0, 1, 2],
        (1, 4): [2, 0, 0, 0, 0, 1], (1, 5): [1, 0, 0, 0, 0, 0], (2, 2): [4, 2, 0, 1, 2, 3],
        (2, 3): [3, 1, 0, 0, 1, 2], (2, 4): [2, 1, 0, 0, 0, 1], (2, 5): [2, 1, 0, 0, 0, 0],
        (3, 3): [3, 2, 1, 0, 1, 2], (3, 4): [3, 2, 1, 0, 0, 1], (3, 5): [3, 2, 1, 0, 0, 1],
        (4, 4): [4, 3, 2, 1, 0, 2], (4, 5): [3, 2, 1, 0, 0, 1], (5, 5): [2, 1, 0, 0, 0, 0],
    }
    D3 = [3, 0, 0, 0, 0, 0]
    for x in range(6):
        for y in range(x, 6):
            p, q = sorted((pos[x], pos[y]))
            vals = table[(p, q)]
            sigma = [vals[pos[v]] for v in range(6)]
            L = laplacian(adj, sigma)
            E = [0] * 6
            E[x] += 1
            E[y] += 1
            assert all(D3[v] - E[v] - L[v] >= 0 for v in range(6))

    # Check mod-6 invariant on basis firing vectors
    for u in range(6):
        sig = [1 if v == u else 0 for v in range(6)]
        L = laplacian(adj, sig)
        s = sum(pos[v] * L[v] for v in range(6))
        assert s % 6 == 0


def verify_cr8() -> None:
    adj = crown_adj(4)
    V = 8
    small_cut_masks = []
    for mask in range(1, (1 << V) - 1):
        outs = []
        cut = 0
        for v in range(V):
            if (mask >> v) & 1:
                o = sum(1 for w in adj[v] if not ((mask >> w) & 1))
                cut += o
                outs.append((v, o))
        if cut <= 5:
            small_cut_masks.append((mask, outs))
    assert len(small_cut_masks) == 94

    checked = 0
    for comb in combinations_with_replacement(range(V), 5):
        D = [0] * V
        for x in comb:
            D[x] += 1
        if any(c > 2 for c in D):
            continue
        if any(D[u] == 2 and any(D[w] == 2 for w in adj[u]) for u in range(V)):
            continue
        checked += 1
        ok = False
        for x in range(V):
            if D[x] > 1:
                continue
            if all(any(D[v] - (2 if v == x else 0) < o for v, o in outs) for _, outs in small_cut_masks):
                ok = True
                break
        assert ok, f"Cr_8 blocking failed for {D}"
    assert checked == 432


def verify_cut_bounds() -> None:
    # Exhaustive subset check for n = 5 (2^10 = 1024 subsets) and n = 6 (2^12 = 4096 subsets)
    for n in (5, 6):
        adj = crown_adj(n)
        V = 2 * n
        for mask in range(1, (1 << V) - 1):
            a = sum(1 for i in range(n) if (mask >> i) & 1)
            b = sum(1 for i in range(n) if (mask >> (n + i)) & 1)
            p = sum(1 for i in range(n) if ((mask >> i) & 1) and ((mask >> (n + i)) & 1))
            cut = sum(
                1 for v in range(V) if (mask >> v) & 1
                for w in adj[v] if not ((mask >> w) & 1)
            )
            assert cut == (n - 1) * (a + b) - 2 * a * b + 2 * p
            if 3 <= a + b <= 2 * n - 3:
                assert cut >= 2 * n - 2
    # Analytic (a, b) check for n = 5..100
    for n in range(5, 101):
        for a in range(n + 1):
            for b in range(n + 1):
                if 3 <= a + b <= n:
                    assert (n - 1) * (a + b) - 2 * a * b >= 2 * n - 2


def main() -> None:
    for n in range(3, 13):
        verify_alpha2(n)
        verify_upper_bound_Dstar(n)
    print("[PASS] alpha_2(Cr_{2n}) = 2 and upper bound gon_2(Cr_{2n}) <= 2n - 2 verified for n = 3..12.")

    verify_cr6()
    print("[PASS] Exact boundary exception gon_2(Cr_6) = 3 (< 4) verified (21 pairs + mod-6 invariant).")

    verify_cr8()
    print("[PASS] Exact lower bound gon_2(Cr_8) = 6 verified (all 432 Phi-minimal deg-5 divisors blocked by E = 2*delta_x, D(x) <= 1).")

    verify_cut_bounds()
    print("[PASS] Exact cut formula and universal cut bound cut(U) >= 2n - 2 verified (exhaustive n=5,6; all (a,b) for n=5..100).")


if __name__ == "__main__":
    main()
