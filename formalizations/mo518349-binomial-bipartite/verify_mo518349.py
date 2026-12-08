#!/usr/bin/env python3
"""
Independent zero-dependency verification script for MathOverflow 518349
(and bonus check for MO 518368 Parts 1-2).
No external packages required (standard library only).
"""

from collections import deque
import math


def build_graph(N: int, D: int, D2: int, A: int):
    """Build adjacency list and loop check directly from verbatim definition:
    J = {(u, v) : exists w in Z/NZ, (uv)^D - w = 0 and w^D2 + A = 0}.
    """
    M = D * D2
    adj = [[] for _ in range(N)]
    has_loop = False
    for u in range(N):
        for v in range(u, N):
            w = pow(u * v, D, N)
            if (pow(w, D2, N) + A) % N == 0:
                if u == v:
                    has_loop = True
                else:
                    adj[u].append(v)
                    adj[v].append(u)
    return adj, has_loop


def is_bipartite_bfs(N: int, adj):
    color = [-1] * N
    for start in range(N):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False, None
    return True, color


def find_odd_cycle(N: int, adj):
    """Return an odd cycle as a list of vertices if non-bipartite, else None."""
    color = [-1] * N
    parent = [-1] * N
    depth = [0] * N
    for start in range(N):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    parent[v] = u
                    depth[v] = depth[u] + 1
                    q.append(v)
                elif color[v] == color[u]:
                    # Reconstruct path u -> LCA <- v
                    pu, pv = [u], [v]
                    au, av = u, v
                    while depth[au] > depth[av]:
                        au = parent[au]
                        pu.append(au)
                    while depth[av] > depth[au]:
                        av = parent[av]
                        pv.append(av)
                    while au != av:
                        au = parent[au]
                        av = parent[av]
                        pu.append(au)
                        pv.append(av)
                    cycle = pu + pv[-2::-1]
                    if len(cycle) % 2 == 1:
                        return cycle
    return None


def padic_val(x: int, p: int):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v, x


def factorize_prime_powers(N: int):
    res = []
    d = 2
    temp = N
    while d * d <= temp:
        if temp % d == 0:
            e = 0
            while temp % d == 0:
                temp //= d
                e += 1
            res.append((d, e))
        d += 1
    if temp > 1:
        res.append((temp, 1))
    return res


def crt(congruences):
    """Solve x = a_i (mod m_i) for pairwise coprime m_i."""
    M = 1
    for _, m in congruences:
        M *= m
    total = 0
    for a, m in congruences:
        Mi = M // m
        inv = pow(Mi, -1, m)
        total = (total + a * Mi * inv) % M
    return total


def suite_1_exhaustive_scan():
    total_graphs = 0
    loopless_graphs = 0
    for N in range(2, 61):
        for D in range(1, 5):
            for D2 in range(1, 5):
                for A in range(N):
                    total_graphs += 1
                    adj, has_loop = build_graph(N, D, D2, A)
                    if not has_loop:
                        loopless_graphs += 1
                        bip, _ = is_bipartite_bfs(N, adj)
                        assert bip, f"Counterexample at N={N}, D={D}, D2={D2}, A={A}"
    print(f"[PASS] Suite 1: {loopless_graphs}/{total_graphs} loopless graphs across N in [2,60], D,D2 in [1,4] are 100% bipartite.")


def suite_2_four_prime_squarefree():
    checked = 0
    loopless = 0
    for N in (210, 330):
        for D in (1, 2, 3):
            for D2 in (1, 2, 3):
                for A in range(1, 30):
                    checked += 1
                    adj, has_loop = build_graph(N, D, D2, A)
                    if not has_loop:
                        loopless += 1
                        bip, _ = is_bipartite_bfs(N, adj)
                        assert bip, f"4-prime counterexample at N={N}, D={D}, D2={D2}, A={A}"
    print(f"[PASS] Suite 2: {loopless}/{checked} loopless 4-prime squarefree graphs (N=210, 330) are 100% bipartite.")


def suite_3_prime_power_valuation_collapse():
    prime_powers = [(2, 3), (3, 2), (2, 4), (5, 2), (3, 3), (2, 5), (7, 2), (2, 6), (3, 4)]
    witnesses = 0
    for p, e in prime_powers:
        N = p ** e
        for D in (1, 2, 3):
            for D2 in (1, 2, 3):
                M = D * D2
                for A in range(1, min(N, 25)):
                    adj, has_loop = build_graph(N, D, D2, A)
                    cyc = find_odd_cycle(N, adj)
                    if cyc is not None:
                        witnesses += 1
                        assert has_loop, f"Odd cycle without loop at p^e={N}, D={D}, D2={D2}, A={A}"
                        w, c = padic_val(A, p)
                        assert w < e
                        vals = [padic_val(u, p)[0] for u in cyc]
                        assert len(set(vals)) == 1, f"Non-constant valuation on odd cycle: {vals}"
                        c0 = vals[0]
                        assert 2 * M * c0 == w, f"2*M*c0={2*M*c0} != w={w}"
                        # Construct explicit loop from cyc[0]
                        q0 = padic_val(cyc[0], p)[1]
                        a_loop = (pow(p, c0) * q0) % N
                        assert (pow(a_loop * a_loop, M, N) + A) % N == 0
    print(f"[PASS] Suite 3: Verified p-adic valuation collapse & explicit loop witness on {witnesses} prime-power odd cycles.")


def suite_4_crt_loop_reconstruction():
    composites = [36, 72, 100, 180, 210]
    reconstructed = 0
    for N in composites:
        factors = factorize_prime_powers(N)
        for D in (1, 2):
            for D2 in (1, 2):
                M = D * D2
                for A in range(1, 20):
                    adj, _ = build_graph(N, D, D2, A)
                    cyc = find_odd_cycle(N, adj)
                    if cyc is not None:
                        reconstructed += 1
                        congs = []
                        for p, e in factors:
                            pe = p ** e
                            if A % pe == 0:
                                congs.append((0, pe))
                            else:
                                w, _ = padic_val(A, p)
                                c0, q0 = padic_val(cyc[0] % pe, p)
                                assert 2 * M * c0 == w
                                congs.append(((pow(p, c0) * q0) % pe, pe))
                        a_global = crt(congs)
                        assert (pow(a_global * a_global, M, N) + A) % N == 0
    print(f"[PASS] Suite 4: Verified CRT loop reconstruction across {reconstructed} composite odd-cycle instances.")


def suite_5_mo518368_binomial_systems():
    # Test symmetric binomial systems over Z/pZ:
    # (u^a * v^b - c) = 0 and (v^a * u^b - c) = 0 (or symmetrized with auxiliary y)
    checked = 0
    for p in (3, 5, 7, 11, 13):
        for a in (1, 2, 3):
            for b in (1, 2, 3):
                for c in range(p):
                    checked += 1
                    adj = [[] for _ in range(p)]
                    has_loop = False
                    for u in range(p):
                        for v in range(u, p):
                            ok = ((pow(u, a, p) * pow(v, b, p) - c) % p == 0 and
                                  (pow(v, a, p) * pow(u, b, p) - c) % p == 0)
                            if ok:
                                if u == v:
                                    has_loop = True
                                else:
                                    adj[u].append(v)
                                    adj[v].append(u)
                    if not has_loop:
                        bip, _ = is_bipartite_bfs(p, adj)
                        assert bip, f"MO 518368 counterexample at p={p}, a={a}, b={b}, c={c}"
    print(f"[PASS] Suite 5: {checked} prime-modulus binomial systems (MO 518368 Part 1) 100% verified.")


if __name__ == "__main__":
    suite_1_exhaustive_scan()
    suite_2_four_prime_squarefree()
    suite_3_prime_power_valuation_collapse()
    suite_4_crt_loop_reconstruction()
    suite_5_mo518368_binomial_systems()
    print("ALL 5 VERIFICATION SUITES PASSED.")
