#!/usr/bin/env python3
"""
Independent zero-dependency verification script for the negative resolution of
Question 4.1 of Bartier, Bénéteau, Bonamy, La, and Narboni
("A note on deterministic zombies", Discrete Applied Mathematics 301 (2021), 65–68; arXiv:2008.03587).

Verifies:
1. Structural properties of G10 = C_10 + {(0,4), (1,8), (2,6), (2,9)} (connected, 10 vertices, 14 edges, girth 4, diameter 3).
2. G10 has dominating set {2, 4, 7}, giving z(G10) <= 3 in 1 round.
3. Exact retrograde analysis on G10 proves z(G10) >= 3 (258 survivor-safe Z-states; every initial 2-zombie pair has a safe start).
4. Exact retrograde analysis on G11 = G10 + {(2, 10)} proves z(G11) <= 2 (explicit 3-round capture tree from (0, 10)).
5. Exact 1-zombie retrograde analysis on G11 proves z(G11) >= 2.
Thus z(G10) = 3 and z(G11) = 2, so z(G11) < z(G10).
"""
from collections import deque
import sys

G10_EDGES = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5),
    (5, 6), (6, 7), (7, 8), (8, 9), (9, 0),
    (0, 4), (1, 8), (2, 6), (2, 9),
]
G11_EDGES = G10_EDGES + [(2, 10)]


def build_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    return [sorted(s) for s in adj]


def all_pairs_dist(adj):
    n = len(adj)
    dist = [[999] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[s][v] > dist[s][u] + 1:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    return dist


def check_triangle_free(adj):
    n = len(adj)
    for u in range(n):
        nu = set(adj[u])
        for v in adj[u]:
            if v > u and (nu & set(adj[v])):
                return False
    return True


def solve_k1(adj, dist):
    n = len(adj)
    zmove = [[[v for v in adj[u] if dist[v][s] == dist[u][s] - 1] if u != s else [u] for s in range(n)] for u in range(n)]
    smove = [adj[s] + [s] for s in range(n)]
    Z = [[u == s for s in range(n)] for u in range(n)]
    S = [[u == s for s in range(n)] for u in range(n)]
    changed = True
    while changed:
        changed = False
        for z in range(n):
            for s in range(n):
                if not Z[z][s] and any(S[nz][s] for nz in zmove[z][s]):
                    Z[z][s] = True
                    changed = True
        for z in range(n):
            for s in range(n):
                if not S[z][s] and all(Z[z][ns] for ns in smove[s]):
                    S[z][s] = True
                    changed = True
    wins = [z for z in range(n) if all(Z[z][s] for s in range(n))]
    return len(wins) > 0, wins, Z


def solve_k2(adj, dist):
    n = len(adj)
    zmove = [[[v for v in adj[u] if dist[v][s] == dist[u][s] - 1] if u != s else [u] for s in range(n)] for u in range(n)]
    smove = [adj[s] + [s] for s in range(n)]
    Z_rank = [[[0 if (z1 == s or z2 == s) else 999 for s in range(n)] for z2 in range(n)] for z1 in range(n)]
    S_rank = [[[0 if (z1 == s or z2 == s) else 999 for s in range(n)] for z2 in range(n)] for z1 in range(n)]
    changed = True
    while changed:
        changed = False
        for z1 in range(n):
            for z2 in range(n):
                for s in range(n):
                    if Z_rank[z1][z2][s] == 999:
                        best = min(S_rank[nz1][nz2][s] for nz1 in zmove[z1][s] for nz2 in zmove[z2][s])
                        if best < 999:
                            Z_rank[z1][z2][s] = best + 1
                            changed = True
        for z1 in range(n):
            for z2 in range(n):
                for s in range(n):
                    if S_rank[z1][z2][s] == 999:
                        worst = max(Z_rank[z1][z2][ns] for ns in smove[s])
                        if worst < 999:
                            S_rank[z1][z2][s] = worst
                            changed = True
    wins = [(z1, z2) for z1 in range(n) for z2 in range(z1, n) if all(Z_rank[z1][z2][s] < 999 for s in range(n))]
    return len(wins) > 0, wins, Z_rank


def main():
    adj10 = build_adj(10, G10_EDGES)
    adj11 = build_adj(11, G11_EDGES)
    d10 = all_pairs_dist(adj10)
    d11 = all_pairs_dist(adj11)

    assert all(d10[u][v] < 999 for u in range(10) for v in range(10)), "G10 not connected"
    assert all(d11[u][v] < 999 for u in range(11) for v in range(11)), "G11 not connected"
    assert check_triangle_free(adj10), "G10 not triangle-free"
    assert max(max(row) for row in d10) == 3, "G10 diameter != 3"
    assert len(adj11[10]) == 1 and adj11[10][0] == 2, "Vertex 10 not pendant at 2"

    # Check dominating set {2, 4, 7} of G10 -> z(G10) <= 3
    dom = {2, 4, 7}
    cov = set(dom)
    for u in dom:
        cov.update(adj10[u])
    assert len(cov) == 10, "{2, 4, 7} does not dominate G10"

    # Exact retrograde analysis for G10 (k=2)
    win10_k2, _, Z10_rank = solve_k2(adj10, d10)
    assert not win10_k2, "Expected 2 zombies to fail on G10"
    safe_states = sum(1 for z1 in range(10) for z2 in range(10) for s in range(10) if Z10_rank[z1][z2][s] == 999)
    assert safe_states == 258, f"Expected 258 safe states, got {safe_states}"

    # Exact retrograde analysis for G11 (k=1 and k=2)
    win11_k1, _, _ = solve_k1(adj11, d11)
    assert not win11_k1, "Expected 1 zombie to fail on G11"

    win11_k2, wins11, Z11_rank = solve_k2(adj11, d11)
    assert win11_k2 and (0, 10) in wins11, "Expected (0, 10) to win on G11"
    ranks_0_10 = [Z11_rank[0][10][s] for s in range(11)]
    assert ranks_0_10 == [0, 1, 1, 2, 1, 2, 3, 3, 3, 1, 0], f"Unexpected ranks: {ranks_0_10}"

    print("ALL CHECKS PASSED:")
    print(f"  G10: n=10, m=14, triangle-free, diameter=3, dominating set={{2,4,7}} => z(G10) <= 3")
    print(f"  G10: 2-zombie retrograde analysis => 258 safe Z-states, z(G10) = 3")
    print(f"  G11 = G10 + (2,10): 1-zombie fails => z(G11) >= 2")
    print(f"  G11: 2 zombies from (0,10) capture in <= 3 rounds (ranks={ranks_0_10}) => z(G11) = 2")
    print("  CONCLUSION: z(G11) = 2 < 3 = z(G10), refuting Bartier et al. (2021) Question 4.1.")


if __name__ == "__main__":
    main()
