#!/usr/bin/env python3
"""
Exact verification script for W-1976 Round 461 (G2-05, Ximing Wang).
Pure Python stdlib only. Deterministic seed 20270131.

1. Suite 1: Independent verification of the two-block Robbins / edge-transitive
   2-dijoin-per-label proof (both connected-label and disconnected-label cases).
2. Suite 2: k-regular bipartite macro graph closure verification (K_{3,3} macro
   of blocks with k=1/3 labels, checking Robbins 2-colors/label closure at b = 2k).
3. Suite 3: b > 2k frontier — single-label unequal-order quotient packing
   nu(Q_j) = r = min(|K_1|, |K_2|) across (3,4) in Z_12, (3,5) in Z_15,
   (3,6) in Z_18, (4,6) in Z_12, (4,5) in Z_20, and (3,4) in non-abelian A_4.
4. Suite 4: Multi-block bridge graphs — 3-block path B_1->B_2->B_3 with unequal
   orders (2,3,2) in Z_6, and 4-block K_{2,2} macro with b = 5 > 2k = 4.
5. Suite 5: Non-regular macro graph probe — K_{2,3} macro of blocks in Z_6
   testing exact tau(Q) vs nu(Q) and label-balance degree deficit.
"""

from collections import deque
import itertools
import math
import random
import time

SEED = 20270131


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


def is_strong(n, arcs):
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    return len(tarjan_sccs(n, adj)) == 1


def is_bridgeless_undirected(n, arcs):
    """Exact bridge test: removing any single edge keeps number of weak components unchanged."""
    base = len(weak_components(n, arcs))
    for i in range(len(arcs)):
        rem = arcs[:i] + arcs[i + 1:]
        if len(weak_components(n, rem)) != base:
            return False
    return True


def robbins_strong_orientation_component(verts, arcs):
    """
    Construct an exact Robbins strong orientation of a connected bridgeless
    undirected multigraph using DFS ear / back-edge orientation.
    Returns (forward_arcs, backward_arcs) with respect to original u->v direction.
    """
    v_map = {v: i for i, v in enumerate(verts)}
    m = len(verts)
    adj = [[] for _ in range(m)]
    for eid, (u, v, *_) in enumerate(arcs):
        lu, lv = v_map[u], v_map[v]
        adj[lu].append((lv, eid, True))   # original u->v
        adj[lv].append((lu, eid, False))  # reverse v->u

    visited = [False] * m
    depth = [0] * m
    used_edge = [False] * len(arcs)
    oriented = {}  # eid -> True if oriented u->v, False if v->u

    def dfs(u, d):
        visited[u] = True
        depth[u] = d
        for w, eid, orig_dir in adj[u]:
            if used_edge[eid]:
                continue
            used_edge[eid] = True
            if not visited[w]:
                # Tree edge: orient down (u -> w)
                oriented[eid] = orig_dir
                dfs(w, d + 1)
            else:
                # Back edge: orient up (u -> w)
                oriented[eid] = orig_dir

    dfs(0, 0)
    fwd = [arcs[i] for i in range(len(arcs)) if oriented[i]]
    bwd = [arcs[i] for i in range(len(arcs)) if not oriented[i]]

    # Verify strongly connected on component
    dir_arcs = [(v_map[a[0]], v_map[a[1]]) if oriented[i] else (v_map[a[1]], v_map[a[0]]) for i, a in enumerate(arcs)]
    assert is_strong(m, dir_arcs), "Robbins orientation failed to be strongly connected!"
    return fwd, bwd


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


def cyclic_mul(s):
    return [[(a + b) % s for b in range(s)] for a in range(s)]


def cyclic_subgroups(s):
    return {d: [i * (s // d) for i in range(d)] for d in range(1, s + 1) if s % d == 0}


def group_s3():
    elems = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0)]
    idx = {e: i for i, e in enumerate(elems)}
    mul = [[idx[tuple(elems[a][elems[b][t]] for t in range(3))] for b in range(6)] for a in range(6)]
    return 6, mul, {"A3": [0, 1, 2], "C2": [0, 3], "S3": list(range(6))}


def group_a4():
    even_perms = [p for p in itertools.permutations(range(4))
                  if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
    idx = {p: i for i, p in enumerate(even_perms)}
    mul = [[idx[tuple(even_perms[a][even_perms[b][t]] for t in range(4))] for b in range(12)] for a in range(12)]
    c3 = [0]
    # Find an element of order 3
    for g in range(1, 12):
        if mul[g][mul[g][g]] == 0:
            c3 = [0, g, mul[g][g]]
            break
    # V4 = identity + all elements of order 2
    v4 = [0] + [g for g in range(1, 12) if mul[g][g] == 0]
    assert len(c3) == 3 and len(v4) == 4
    return 12, mul, {"C3": c3, "V4": v4}


def build_label_quotient(s, mul, K1, K2, phi):
    c1, q1 = {}, 0
    for g in range(s):
        if g in c1:
            continue
        for x in K1:
            c1[mul[g][x]] = q1
        q1 += 1
    c2, q2 = {}, 0
    for g in range(s):
        if g in c2:
            continue
        for x in K2:
            c2[mul[g][x]] = q2
        q2 += 1
    arcs = [(c1[g], q1 + c2[mul[g][phi]], g) for g in range(s)]
    return q1, q2, q1 + q2, arcs


def greedy_dijoin_pack(n, arcs, num_colors, seed_off=0, max_tries=800):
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


def suite1_two_block_robbins_verification():
    print("=== Suite 1: Two-Block Robbins / Edge-Transitive Proof Verification ===")
    cases = [
        ("Z_6, (2,3), phi=(0,0,1)", 6, cyclic_mul(6), [0, 3], [0, 2, 4], [0, 0, 1], True),
        ("Z_12, (3,4), phi=(0,0,1)", 12, cyclic_mul(12), [0, 4, 8], [0, 3, 6, 9], [0, 0, 1], True),
        ("S_3, (C2,A3), phi=(0,0,1)", 6, group_s3()[1], [0, 3], [0, 1, 2], [0, 0, 1], True),
        ("Z_12, (2,3), phi=(0,0,1) [disc-label]", 12, cyclic_mul(12), [0, 6], [0, 4, 8], [0, 0, 1], False),
    ]
    for label, s, mul, K1, K2, phi, expect_conn_label in cases:
        # Build union Q
        c1, q1 = {}, 0
        for g in range(s):
            if g in c1:
                continue
            for x in K1:
                c1[mul[g][x]] = q1
            q1 += 1
        c2, q2 = {}, 0
        for g in range(s):
            if g in c2:
                continue
            for x in K2:
                c2[mul[g][x]] = q2
            q2 += 1
        n_q = q1 + q2
        all_arcs = []
        label_dijoins = []
        label_comps = []
        for j, p in enumerate(phi):
            l_arcs = [(c1[g], q1 + c2[mul[g][p]], g, j) for g in range(s)]
            all_arcs.extend(l_arcs)
            assert is_bridgeless_undirected(n_q, l_arcs), f"{label} label {j} has bridge!"
            comps = weak_components(n_q, l_arcs)
            label_comps.append(len(comps))
            fwd_all, bwd_all = [], []
            for comp in comps:
                cset = set(comp)
                carcs = [a for a in l_arcs if a[0] in cset and a[1] in cset]
                f, b = robbins_strong_orientation_component(comp, carcs)
                fwd_all.extend(f)
                bwd_all.extend(b)
            label_dijoins.append((fwd_all, bwd_all))

        assert len(weak_components(n_q, all_arcs)) == 1
        if expect_conn_label:
            assert all(lc == 1 for lc in label_comps)
            # Each label independently gives 2 dijoins of the FULL Q!
            total_2k = []
            for f, b in label_dijoins:
                assert is_dijoin(n_q, all_arcs, f)
                assert is_dijoin(n_q, all_arcs, b)
                total_2k.extend([f, b])
            assert len(total_2k) == 2 * len(phi)
            print(f"  {label}: label_comps={label_comps}, Robbins yields {len(total_2k)}/{2*len(phi)} FULL Q-dijoins")
        else:
            assert any(lc > 1 for lc in label_comps)
            # Single disconnected label fails full-Q dijoin, so test union 2k-pack directly
            ok_single = sum(is_dijoin(n_q, all_arcs, f) for f, _ in label_dijoins)
            ok_both = sum(is_dijoin(n_q, all_arcs, f) and is_dijoin(n_q, all_arcs, b) for f, b in label_dijoins)
            p6 = greedy_dijoin_pack(n_q, all_arcs, 2 * len(phi), seed_off=11)
            assert p6 is not None
            print(f"  {label}: label_comps={label_comps}, Robbins full-Q pairs={ok_both}/3 (fwd={ok_single}/3), union packs {len(p6)}/6 Q-dijoins")
    print("  PASS")


def suite2_k_regular_bipartite_macro_closure():
    print("=== Suite 2: k-Regular Bipartite Macro Closure (K_{3,3} of blocks, b=2k) ===")
    # Macro graph H_M = vec{K}_{3,3} (3 source blocks U_0,U_1,U_2 -> 3 sink blocks W_0,W_1,W_2)
    # Each macro arc has k=1 bridge label (so b = 2k = 2? No, take k=2 -> b=4!)
    # Actually take H_M = vec{K}_{3,3} with each macro arc carrying k=1 label in Z_6
    # and internal orders (2, 3) (non-trivial!) so each macro arc is a bridgeless edge-transitive
    # connected (2,3)-biregular graph Q_e with 3+2=5 coset vertices!
    # For a k-regular bipartite macro graph, Robbins gives 2 colors per label = 2k!
    s = 6
    mul = cyclic_mul(s)
    subs = cyclic_subgroups(s)
    # Assign coset offsets per block
    blocks = []  # 6 blocks: 0..2 sources (K ord 2 -> 3 cosets), 3..5 sinks (K ord 3 -> 2 cosets)
    offsets = []
    cur = 0
    for i in range(6):
        K = subs[2] if i < 3 else subs[3]
        c = {}
        q = 0
        for g in range(s):
            if g in c:
                continue
            for x in K:
                c[mul[g][x]] = q
            q += 1
        blocks.append((K, c, q))
        offsets.append(cur)
        cur += q
    n_q = cur  # 3*3 + 3*2 = 15 coset vertices
    # 3-regular bipartite macro edges: K_{3,3} -> 9 macro edges, each with k=1 bridge (phi=0)
    # Decompose K_{3,3} into 3 perfect matchings (each gives 1 spanning union of connected Q_e -> 2 colors!)
    # Total colors = 3 * 2 = 6? Wait: each matching hits ALL 6 blocks, and each Q_e is connected,
    # so each matching's Robbins orientation gives 2 dijoins of the FULL Q -> 2*3 = 6 dijoins!
    # Wait: the block-level regularity is k_block = 3 (each source block has 3 macro edges) and
    # each Q_e has deg (2, 3), so min vertex degree of Q is 3*2 = 6!
    all_arcs = []
    matchings = [[(u, 3 + (u + r) % 3) for u in range(3)] for r in range(3)]
    matching_dijoins = []
    for r, M in enumerate(matchings):
        fwd_r, bwd_r = [], []
        for u_b, w_b in M:
            _, c1, q1 = blocks[u_b]
            _, c2, q2 = blocks[w_b]
            e_arcs = [(offsets[u_b] + c1[g], offsets[w_b] + c2[g], g, r, u_b, w_b) for g in range(s)]
            all_arcs.extend(e_arcs)
            verts = sorted({a[0] for a in e_arcs} | {a[1] for a in e_arcs})
            assert len(weak_components(n_q, e_arcs)) == n_q - len(verts) + 1
            f, b = robbins_strong_orientation_component(verts, e_arcs)
            fwd_r.extend(f)
            bwd_r.extend(b)
        matching_dijoins.extend([fwd_r, bwd_r])

    tau_q = exact_min_dicut(n_q, all_arcs)
    for c, J in enumerate(matching_dijoins):
        assert is_dijoin(n_q, all_arcs, J), f"Matching Robbins color {c} failed!"
    assert tau_q == 6 and len(matching_dijoins) == 6
    print(f"  K_{{3,3}} macro (Z_6, src |K|=2, snk |K|=3, k=1/edge): n_q={n_q}, |A|={len(all_arcs)}, tau(Q)={tau_q}, nu(Q)={len(matching_dijoins)} (EXACT via Robbins!)")
    print("  PASS")


def suite3_b_gt_2k_single_label_frontier():
    print("=== Suite 3: b > 2k Frontier — Single-Label Unequal-Order Packing nu(Q_j) vs r=min|K_i| ===")
    cases = [
        ("(3,4) in Z_12", 12, cyclic_mul(12), cyclic_subgroups(12)[3], cyclic_subgroups(12)[4], 0),
        ("(3,5) in Z_15", 15, cyclic_mul(15), cyclic_subgroups(15)[3], cyclic_subgroups(15)[5], 0),
        ("(3,7) in Z_21", 21, cyclic_mul(21), cyclic_subgroups(21)[3], cyclic_subgroups(21)[7], 0),
        ("(4,6) in Z_12", 12, cyclic_mul(12), cyclic_subgroups(12)[4], cyclic_subgroups(12)[6], 0),
        ("(4,5) in Z_20", 20, cyclic_mul(20), cyclic_subgroups(20)[4], cyclic_subgroups(20)[5], 0),
        ("(3,4) in A_4 (non-abelian)", 12, group_a4()[1], group_a4()[2]["C3"], group_a4()[2]["V4"], 0),
    ]
    for idx, (label, s, mul, K1, K2, phi) in enumerate(cases):
        q1, q2, n_q, arcs_q = build_label_quotient(s, mul, K1, K2, phi)
        assert len(weak_components(n_q, arcs_q)) == 1
        tau_q = exact_min_dicut(n_q, arcs_q)
        r = min(len(K1), len(K2))
        assert tau_q == r, f"{label}: tau={tau_q} != r={r}"
        packs = greedy_dijoin_pack(n_q, arcs_q, r, seed_off=100 + idx)
        assert packs is not None, f"{label}: failed to pack r={r} dijoins!"
        print(f"  {label}: q=({q1},{q2}), |E|={len(arcs_q)}, tau(Q_j)={tau_q}, nu(Q_j)={len(packs)} == r (beats Robbins 2 by +{r-2}!)")
    print("  PASS")


def suite4_multiblock_bridge_graphs():
    print("=== Suite 4: Multi-Block Bridge Graphs (3-Block Path & 4-Block K_{2,2} Macro, b>2k) ===")
    s = 6
    mul = cyclic_mul(s)
    subs = cyclic_subgroups(s)

    # (A) 3-block path B1 -> B2 -> B3 with unequal orders (2, 3, 2) in Z_6, k=3 bridges each
    # B1: 3 cosets, B2: 2 cosets, B3: 3 cosets => n_q = 8, |E| = 36
    # Wait: make sure B1 -> B2 -> B3 has exact coset offsets
    def coset_map(K):
        c, q = {}, 0
        for g in range(s):
            if g in c:
                continue
            for x in K:
                c[mul[g][x]] = q
            q += 1
        return c, q

    c1, q1 = coset_map(subs[2])
    c2, q2 = coset_map(subs[3])
    c3, q3 = coset_map(subs[2])
    n_p = q1 + q2 + q3
    arcs_p = []
    for j, phi in enumerate([0, 0, 1]):
        for g in range(s):
            arcs_p.append((c1[g], q1 + c2[mul[g][phi]], g, 0, j))
            arcs_p.append((q1 + c2[g], q1 + q2 + c3[mul[g][phi]], g, 1, j))
    tau_p = exact_min_dicut(n_p, arcs_p)
    packs_p = greedy_dijoin_pack(n_p, arcs_p, tau_p, seed_off=201)
    assert packs_p is not None and tau_p == 6
    print(f"  3-block path (2,3,2) in Z_6, k=3: n_q={n_p}, |A|={len(arcs_p)}, tau(Q)={tau_p}, nu(Q)={len(packs_p)} (EXACT)")

    # (B) 4-block K_{2,2} macro with k=2 bridges/edge, b = 5 > 2k = 4, unequal orders (2,3) in Z_6
    # Source blocks U0, U1 (ord 2 -> 3 cosets each); sink blocks W0, W1 (ord 3 -> 2 cosets each)
    # n_q = 3+3+2+2 = 10, 4 macro edges * 2 bridges * 6 = 48 arcs
    # Each U_i has 2 macro edges -> deg 2 * 2 * 2 = 8; each W_j has 2 * 2 * 3 = 12
    off = [0, 3, 6, 8]
    n_4 = 10
    arcs_4 = []
    for u_b in range(2):
        for w_b in range(2):
            for j, phi in enumerate([0, 1]):
                for g in range(s):
                    arcs_4.append((off[u_b] + c1[g], off[2 + w_b] + c2[mul[g][phi]], g, u_b, w_b, j))
    tau_4 = exact_min_dicut(n_4, arcs_4)
    packs_4 = greedy_dijoin_pack(n_4, arcs_4, tau_4, seed_off=202)
    assert packs_4 is not None and tau_4 == 8
    print(f"  4-block K_{{2,2}} macro (2,3) in Z_6, k=2: n_q={n_4}, |A|={len(arcs_4)}, tau(Q)={tau_4}, nu(Q)={len(packs_4)} (EXACT, >= b=5!)")
    print("  PASS")


def suite5_nonregular_macro_probe():
    print("=== Suite 5: Non-Regular Macro Graph Probe (K_{2,3} Macro of Blocks in Z_6) ===")
    # 2 source blocks U0, U1 (out-deg 3 macro edges each, |K|=2 -> 3 cosets each)
    # 3 sink blocks W0, W1, W2 (in-deg 2 macro edges each, |K|=3 -> 2 cosets each)
    # k=1 bridge per macro edge (phi=0):
    # Each source coset has out-deg 3 * 2 = 6; each sink coset has in-deg 2 * 3 = 6!
    # Wait — that BALANCES to 6-regular in Q! Check also k_unbal with |K_src|=2, |K_snk|=2:
    # then src deg = 3*2 = 6, snk deg = 2*2 = 4 (non-regular in Q too!).
    s = 6
    mul = cyclic_mul(s)
    subs = cyclic_subgroups(s)

    def coset_map(K):
        c, q = {}, 0
        for g in range(s):
            if g in c:
                continue
            for x in K:
                c[mul[g][x]] = q
            q += 1
        return c, q

    # (a) Balanced K_{2,3} with (|K_src|, |K_snk|) = (2, 3) -> 3*2 == 2*3 == 6!
    cs, qs = coset_map(subs[2])
    ct, qt = coset_map(subs[3])
    off_a = [0, 3, 6, 8, 10]
    n_a = 12
    arcs_a = []
    for u_b in range(2):
        for w_b in range(3):
            for g in range(s):
                arcs_a.append((off_a[u_b] + cs[g], off_a[2 + w_b] + ct[g], g, u_b, w_b))
    tau_a = exact_min_dicut(n_a, arcs_a)
    packs_a = greedy_dijoin_pack(n_a, arcs_a, tau_a, seed_off=301)
    assert packs_a is not None and tau_a == 6
    print(f"  K_{{2,3}} balanced (2,3) Z_6: Q is 6-regular (n_q={n_a}, |A|={len(arcs_a)}), tau(Q)={tau_a}, nu(Q)={len(packs_a)} (EXACT)")

    # (b) Unbalanced K_{2,3} with (|K_src|, |K_snk|) = (2, 2) -> src deg 6, snk deg 4!
    off_b = [0, 3, 6, 9, 12]
    n_b = 15
    arcs_b = []
    for u_b in range(2):
        for w_b in range(3):
            for g in range(s):
                arcs_b.append((off_b[u_b] + cs[g], off_b[2 + w_b] + cs[mul[g][(u_b + w_b) % 2]], g, u_b, w_b))
    tau_b = exact_min_dicut(n_b, arcs_b)
    packs_b = greedy_dijoin_pack(n_b, arcs_b, tau_b, seed_off=302)
    assert packs_b is not None and tau_b == 4
    print(f"  K_{{2,3}} unbalanced (2,2) Z_6: Q is (6,4)-biregular (n_q={n_b}, |A|={len(arcs_b)}), tau(Q)={tau_b}, nu(Q)={len(packs_b)} (EXACT)")
    print("  PASS")


def main():
    t0 = time.time()
    random.seed(SEED)
    suite1_two_block_robbins_verification()
    suite2_k_regular_bipartite_macro_closure()
    suite3_b_gt_2k_single_label_frontier()
    suite4_multiblock_bridge_graphs()
    suite5_nonregular_macro_probe()
    elapsed = time.time() - t0
    print(f"ALL 5/5 SUITES PASSED (seed={SEED}, elapsed={elapsed:.3f}s)")


if __name__ == "__main__":
    main()
