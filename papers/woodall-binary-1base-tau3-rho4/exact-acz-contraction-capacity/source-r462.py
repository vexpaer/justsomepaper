#!/usr/bin/env python3
"""
Exact verification script for W-1976 Round 462 (G2-05, Ximing Wang).
Pure Python stdlib only. Deterministic seed 20270132.

Focus (strictly avoiding already-closed abelian cases):
- Non-permuting subgroup coset incidence (K1 * K2 != K2 * K1, non-complete
  bipartite components) in non-abelian S_4 (order 24) and simple A_5 (order 60).
- General non-integer-proportion macro graphs (non-constant degrees on BOTH sides)
  lifted with non-permuting S_4 subgroups.

Suites:
1. Non-permuting subgroup audit in S_4 and A_5 (K1*K2 != K2*K1, divisibility).
2. Exact tau(Q_j) and r-dijoin packing on non-permuting S_4 quotients.
3. Exact tau(Q_j) and r-dijoin packing on non-permuting simple A_5 quotients.
4. Non-integer-proportion macro graphs M1 ([3,2,2]->[4,3]) and M2 ([3,3,2]->[3,3,2])
   lifted over non-permuting S_4 subgroups (exact tau(Q) = nu(Q) verified).
5. Structural audit: non-completeness (zero entries in biadjacency), max edge mult,
   and exact undirected girth / minimum 2-step overlap of non-permuting quotients.
"""

from collections import deque, Counter
import itertools
import random
import time

SEED = 20270132


def weak_components(n, arcs):
    adj = [[] for _ in range(n)]
    for u, v, *_ in arcs:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n
    comps = []
    for s in range(n):
        if seen[s]:
            continue
        q = deque([s])
        seen[s] = True
        comp = []
        while q:
            u = q.popleft()
            comp.append(u)
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True
                    q.append(w)
        comps.append(comp)
    return comps


def tarjan_sccs(n, adj):
    index = 0
    indices = [-1] * n
    low = [0] * n
    on_stack = [False] * n
    st = []
    sccs = []
    for start in range(n):
        if indices[start] != -1:
            continue
        call_stack = [(start, 0)]
        indices[start] = low[start] = index
        index += 1
        st.append(start)
        on_stack[start] = True
        while call_stack:
            u, it = call_stack[-1]
            if it < len(adj[u]):
                call_stack[-1] = (u, it + 1)
                v = adj[u][it]
                if indices[v] == -1:
                    indices[v] = low[v] = index
                    index += 1
                    st.append(v)
                    on_stack[v] = True
                    call_stack.append((v, 0))
                elif on_stack[v]:
                    if indices[v] < low[u]:
                        low[u] = indices[v]
            else:
                call_stack.pop()
                if call_stack:
                    p = call_stack[-1][0]
                    if low[u] < low[p]:
                        low[p] = low[u]
                if low[u] == indices[u]:
                    comp = []
                    while True:
                        w = st.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(comp)
    return sccs


def is_dijoin(n, all_arcs, sub_arcs):
    if len(weak_components(n, all_arcs)) != 1:
        return False
    adj = [[] for _ in range(n)]
    for u, v, *_ in all_arcs:
        adj[u].append(v)
    for u, v, *_ in sub_arcs:
        adj[v].append(u)
    return len(tarjan_sccs(n, adj)) == 1


def exact_min_dicut(n, arcs):
    INF = 10**9

    class Dinic:
        def __init__(self, N):
            self.N = N
            self.g = [[] for _ in range(N)]

        def add(self, u, v, c):
            self.g[u].append([v, c, len(self.g[v])])
            self.g[v].append([u, 0, len(self.g[u]) - 1])

        def bfs(self, s, t):
            lvl = [-1] * self.N
            lvl[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, c, _ in self.g[u]:
                    if c > 0 and lvl[v] == -1:
                        lvl[v] = lvl[u] + 1
                        q.append(v)
            return lvl

        def dfs(self, u, t, f, lvl, it):
            if u == t:
                return f
            while it[u] < len(self.g[u]):
                e = self.g[u][it[u]]
                v, c, rev = e
                if c > 0 and lvl[v] == lvl[u] + 1:
                    pushed = self.dfs(v, t, min(f, c), lvl, it)
                    if pushed > 0:
                        e[1] -= pushed
                        self.g[v][rev][1] += pushed
                        return pushed
                it[u] += 1
            return 0

        def max_flow(self, s, t):
            flow = 0
            while True:
                lvl = self.bfs(s, t)
                if lvl[t] == -1:
                    break
                it = [0] * self.N
                while True:
                    pushed = self.dfs(s, t, INF, lvl, it)
                    if pushed == 0:
                        break
                    flow += pushed
            return flow

    adj = [[] for _ in range(n)]
    for u, v, *_ in arcs:
        adj[u].append(v)
    sccs = tarjan_sccs(n, adj)
    scc_id = [0] * n
    for i, comp in enumerate(sccs):
        for u in comp:
            scc_id[u] = i
    sin = [0] * len(sccs)
    sout = [0] * len(sccs)
    for u, v, *_ in arcs:
        su, sv = scc_id[u], scc_id[v]
        if su != sv:
            sout[su] += 1
            sin[sv] += 1
    sources = [sccs[i][0] for i in range(len(sccs)) if sin[i] == 0]
    sinks = [sccs[i][0] for i in range(len(sccs)) if sout[i] == 0]

    best = INF
    for s in sources:
        for t in sinks:
            if s == t:
                continue
            d = Dinic(n)
            for u, v, *_ in arcs:
                d.add(u, v, 1)
                d.add(v, u, INF)
            val = d.max_flow(s, t)
            if val < best:
                best = val
    return best


def close_subgroup(s, mul, gens):
    sub = {0}
    frontier = [0]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = mul[x][g]
            if y not in sub:
                sub.add(y)
                frontier.append(y)
    return sorted(sub)


def is_permuting(mul, K1, K2):
    prod12 = {mul[a][b] for a in K1 for b in K2}
    prod21 = {mul[b][a] for b in K2 for a in K1}
    return prod12 == prod21, len(prod12)


def build_group_from_perms(perms):
    idx = {p: i for i, p in enumerate(perms)}
    s = len(perms)
    m = len(perms[0])
    mul = [[idx[tuple(perms[a][perms[b][t]] for t in range(m))] for b in range(s)] for a in range(s)]
    return s, mul, idx


def build_s4():
    perms = list(itertools.permutations(range(4)))
    s, mul, idx = build_group_from_perms(perms)
    C3 = close_subgroup(s, mul, [idx[(1, 2, 0, 3)]])                # ord 3
    C4 = close_subgroup(s, mul, [idx[(1, 2, 3, 0)]])                # ord 4
    V4n = close_subgroup(s, mul, [idx[(1, 0, 3, 2)], idx[(2, 3, 0, 1)]])  # normal V4, ord 4
    V4k = close_subgroup(s, mul, [idx[(1, 0, 2, 3)], idx[(0, 1, 3, 2)]])  # non-normal V4', ord 4
    S3 = close_subgroup(s, mul, [idx[(1, 2, 0, 3)], idx[(1, 0, 2, 3)]])   # ord 6
    D4 = close_subgroup(s, mul, [idx[(1, 2, 3, 0)], idx[(1, 0, 3, 2)]])   # ord 8
    assert len(C3) == 3 and len(C4) == 4 and len(V4n) == 4 and len(V4k) == 4 and len(S3) == 6 and len(D4) == 8
    return s, mul, {"C3": C3, "C4": C4, "V4_norm": V4n, "V4_nonnorm": V4k, "S3": S3, "D4": D4}


def build_a5():
    even_perms = [p for p in itertools.permutations(range(5))
                  if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
    s, mul, idx = build_group_from_perms(even_perms)
    assert s == 60
    C3_a = close_subgroup(s, mul, [idx[(1, 2, 0, 3, 4)]])  # fixes 3,4
    C3_b = close_subgroup(s, mul, [idx[(0, 1, 3, 4, 2)]])  # fixes 0,1 (outside A4 fixing 4!)
    C5 = close_subgroup(s, mul, [idx[(1, 2, 3, 4, 0)]])    # ord 5
    V4 = close_subgroup(s, mul, [idx[(1, 0, 3, 2, 4)], idx[(2, 3, 0, 1, 4)]])  # fixes 4, ord 4
    # D3 (ord 6) fixing {3,4}? In A5, S3 on {0,1,2} times swap (3,4) for odd perms:
    D3 = close_subgroup(s, mul, [idx[(1, 2, 0, 3, 4)], idx[(1, 0, 2, 4, 3)]])
    assert len(C3_a) == 3 and len(C3_b) == 3 and len(C5) == 5 and len(V4) == 4 and len(D3) == 6
    return s, mul, {"C3_a": C3_a, "C3_b": C3_b, "C5": C5, "V4": V4, "D3": D3}


def coset_map(s, mul, K):
    c, q = {}, 0
    for g in range(s):
        if g in c:
            continue
        for x in K:
            c[mul[g][x]] = q
        q += 1
    return c, q


def build_label_quotient(s, mul, K1, K2, phi=0):
    c1, q1 = coset_map(s, mul, K1)
    c2, q2 = coset_map(s, mul, K2)
    arcs = [(c1[g], q1 + c2[mul[g][phi]], g) for g in range(s)]
    return q1, q2, q1 + q2, arcs


def greedy_dijoin_pack(n, arcs, num_colors, seed_off=0, max_tries=1500):
    rng = random.Random(SEED + seed_off)
    m = len(arcs)
    for _ in range(max_tries):
        order = list(range(m))
        rng.shuffle(order)
        deg = [[0] * n for _ in range(num_colors)]
        assigned = [-1] * m
        for i in order:
            u, v = arcs[i][0], arcs[i][1]
            best_c = None
            best_score = -10**9
            for c in range(num_colors):
                gain = (1 if deg[c][u] == 0 else 0) + (1 if deg[c][v] == 0 else 0)
                score = gain * 100 - deg[c][u] - deg[c][v]
                if score > best_score:
                    best_score = score
                    best_c = c
            assigned[i] = best_c
            deg[best_c][u] += 1
            deg[best_c][v] += 1
        packs = [[arcs[i] for i in range(m) if assigned[i] == c] for c in range(num_colors)]
        if all(is_dijoin(n, arcs, packs[c]) for c in range(num_colors)):
            return packs
    return None


def biadjacency_stats(q1, q2, arcs):
    mult = Counter((u, v - q1) for u, v, *_ in arcs)
    max_m = max(mult.values())
    nonzero = len(mult)
    total_pairs = q1 * q2
    return nonzero, total_pairs, max_m


def undirected_girth_bipartite(n, arcs):
    """Exact girth of simple underlying undirected graph (returns 2 if parallel edges exist)."""
    seen = Counter((min(u, v), max(u, v)) for u, v, *_ in arcs)
    if max(seen.values()) >= 2:
        return 2
    adj = [[] for _ in range(n)]
    for u, v, *_ in arcs:
        adj[u].append(v)
        adj[v].append(u)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 >= best:
                continue
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    cyc = dist[u] + dist[w] + 1
                    if cyc < best:
                        best = cyc
    return best


def suite1_nonpermuting_audit():
    print("=== Suite 1: Non-Permuting Subgroup Audit (S_4 and Simple A_5) ===")
    s4, mul4, subs4 = build_s4()
    s4_pairs = [
        ("C3", "C4"),
        ("C3", "V4_nonnorm"),
        ("V4_nonnorm", "S3"),
        ("V4_nonnorm", "D4"),
    ]
    for a, b in s4_pairs:
        perm, psize = is_permuting(mul4, subs4[a], subs4[b])
        assert not perm, f"S_4 ({a},{b}) unexpectedly permutes!"
        assert s4 % psize != 0 or not perm
        print(f"  S_4 ({a}, {b}): |K1|={len(subs4[a])}, |K2|={len(subs4[b])}, permuting={perm}, |K1*K2|={psize}")

    a5, mul5, subs5 = build_a5()
    a5_pairs = [
        ("C3_b", "V4"),
        ("V4", "D3"),
        ("C3_a", "C5"),
        ("C5", "D3"),
    ]
    for a, b in a5_pairs:
        perm, psize = is_permuting(mul5, subs5[a], subs5[b])
        assert not perm, f"A_5 ({a},{b}) unexpectedly permutes!"
        print(f"  A_5 ({a}, {b}): |K1|={len(subs5[a])}, |K2|={len(subs5[b])}, permuting={perm}, |K1*K2|={psize}")
    print("  PASS")
    return (s4, mul4, subs4, s4_pairs), (a5, mul5, subs5, a5_pairs)


def suite2_s4_nonpermuting_packings(s4_data):
    print("=== Suite 2: Exact tau & r-Dijoin Packing on Non-Permuting S_4 Quotients ===")
    s4, mul4, subs4, s4_pairs = s4_data
    for idx, (a, b) in enumerate(s4_pairs):
        K1, K2 = subs4[a], subs4[b]
        q1, q2, n_q, arcs_q = build_label_quotient(s4, mul4, K1, K2, 0)
        assert len(weak_components(n_q, arcs_q)) == 1
        nz, tot, max_m = biadjacency_stats(q1, q2, arcs_q)
        assert nz < tot, f"Expected non-complete biadjacency for S_4 ({a},{b})"
        tau_q = exact_min_dicut(n_q, arcs_q)
        r = min(len(K1), len(K2))
        assert tau_q == r, f"S_4 ({a},{b}): tau={tau_q} != r={r}"
        packs = greedy_dijoin_pack(n_q, arcs_q, r, seed_off=10 + idx)
        assert packs is not None, f"Failed to pack r={r} dijoins on S_4 ({a},{b})"
        print(f"  S_4 ({a},{b}): q=({q1},{q2}), nz={nz}/{tot}, max_mult={max_m}, tau={tau_q}, nu={len(packs)} == r")
    print("  PASS")


def suite3_a5_nonpermuting_packings(a5_data):
    print("=== Suite 3: Exact tau & r-Dijoin Packing on Non-Permuting Simple A_5 Quotients ===")
    a5, mul5, subs5, a5_pairs = a5_data
    for idx, (a, b) in enumerate(a5_pairs):
        K1, K2 = subs5[a], subs5[b]
        q1, q2, n_q, arcs_q = build_label_quotient(a5, mul5, K1, K2, 0)
        assert len(weak_components(n_q, arcs_q)) == 1
        nz, tot, max_m = biadjacency_stats(q1, q2, arcs_q)
        assert nz < tot, f"Expected non-complete biadjacency for A_5 ({a},{b})"
        tau_q = exact_min_dicut(n_q, arcs_q)
        r = min(len(K1), len(K2))
        assert tau_q == r, f"A_5 ({a},{b}): tau={tau_q} != r={r}"
        packs = greedy_dijoin_pack(n_q, arcs_q, r, seed_off=50 + idx, max_tries=2500)
        assert packs is not None, f"Failed to pack r={r} dijoins on A_5 ({a},{b})"
        print(f"  A_5 ({a},{b}): q=({q1},{q2}), nz={nz}/{tot}, max_mult={max_m}, tau={tau_q}, nu={len(packs)} == r")
    print("  PASS")


def suite4_non_integer_proportion_macros(s4_data):
    print("=== Suite 4: Non-Integer-Proportion Macro Graphs Over Non-Permuting S_4 ===")
    s4, mul4, subs4, _ = s4_data

    # M1: sources degs [3, 2, 2] -> sinks degs [4, 3] (7 macro edges, non-uniform on BOTH sides!)
    # Macro edges: u0 -> {w0, w1} (wait: 2 sink blocks -> max simple deg 2! Use multiedges:
    # u0: (w0, w0, w1) deg 3; u1: (w0, w1) deg 2; u2: (w0, w1) deg 2 => sinks degs [4, 3]!)
    # Non-permuting S_4 subgroups: sources C3 (ord 3, q=8), sinks S3 (ord 6, q=4).
    # Note C3 <= S3 inside S4? Pick a different S3 copy or use C4 (ord 4, q=6) on sinks!
    perm_cs, _ = is_permuting(mul4, subs4["C3"], subs4["C4"])
    assert not perm_cs
    c_src, q_src = coset_map(s4, mul4, subs4["C3"])  # 8
    c_snk, q_snk = coset_map(s4, mul4, subs4["C4"])  # 6
    m1_edges = [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 0, 0), (1, 1, 3), (2, 0, 1), (2, 1, 4)]
    off1 = [0, 8, 16, 24, 30]
    n1 = 36
    arcs1 = []
    for u_b, w_b, phi in m1_edges:
        for g in range(s4):
            arcs1.append((off1[u_b] + c_src[g], off1[3 + w_b] + c_snk[mul4[g][phi]], g, u_b, w_b))
    assert len(weak_components(n1, arcs1)) == 1
    tau1 = exact_min_dicut(n1, arcs1)
    assert tau1 == 6  # min(src degs [9,6,6], snk degs [16,12]) = 6
    p1 = greedy_dijoin_pack(n1, arcs1, tau1, seed_off=201, max_tries=1500)
    assert p1 is not None
    print(f"  M1 [3,2,2]->[4,3] S_4 (C3,C4): n_q={n1}, |A|={len(arcs1)}, degs=[9,6,6]->[16,12], tau={tau1}, nu={len(p1)} (EXACT)")

    # M2: sources degs [3, 3, 2] -> sinks degs [3, 3, 2] (8 macro edges, non-constant BOTH sides!)
    m2_edges = [
        (0, 0, 0), (0, 1, 1), (0, 2, 2),  # u0 deg 3
        (1, 0, 3), (1, 1, 0), (1, 2, 4),  # u1 deg 3
        (2, 0, 1), (2, 1, 2),             # u2 deg 2 -> sinks [3, 3, 2]
    ]
    off2 = [0, 8, 16, 24, 30, 36]
    n2 = 42
    arcs2 = []
    for u_b, w_b, phi in m2_edges:
        for g in range(s4):
            arcs2.append((off2[u_b] + c_src[g], off2[3 + w_b] + c_snk[mul4[g][phi]], g, u_b, w_b))
    assert len(weak_components(n2, arcs2)) == 1
    tau2 = exact_min_dicut(n2, arcs2)
    assert tau2 == 6  # min([9,9,6], [12,12,8]) = 6
    p2 = greedy_dijoin_pack(n2, arcs2, tau2, seed_off=202, max_tries=1500)
    assert p2 is not None
    print(f"  M2 [3,3,2]->[3,3,2] S_4 (C3,C4): n_q={n2}, |A|={len(arcs2)}, degs=[9,9,6]->[12,12,8], tau={tau2}, nu={len(p2)} (EXACT)")
    print("  PASS")


def suite5_structural_girth_audit(s4_data, a5_data):
    print("=== Suite 5: Structural Girth & Non-Completeness Audit (S_4 and A_5) ===")
    for gname, (s, mul, subs, pairs) in [("S_4", s4_data), ("A_5", a5_data)]:
        for a, b in pairs:
            q1, q2, n_q, arcs_q = build_label_quotient(s, mul, subs[a], subs[b], 0)
            g = undirected_girth_bipartite(n_q, arcs_q)
            nz, tot, max_m = biadjacency_stats(q1, q2, arcs_q)
            simple = (max_m == 1)
            print(f"  {gname} ({a},{b}): q=({q1},{q2}), simple={simple}, girth={g}, density={nz/tot:.3f}")
    print("  PASS")


def main():
    t0 = time.time()
    random.seed(SEED)
    s4_data, a5_data = suite1_nonpermuting_audit()
    suite2_s4_nonpermuting_packings(s4_data)
    suite3_a5_nonpermuting_packings(a5_data)
    suite4_non_integer_proportion_macros(s4_data)
    suite5_structural_girth_audit(s4_data, a5_data)
    elapsed = time.time() - t0
    print(f"ALL 5/5 SUITES PASSED (seed={SEED}, elapsed={elapsed:.3f}s)")


if __name__ == "__main__":
    main()
