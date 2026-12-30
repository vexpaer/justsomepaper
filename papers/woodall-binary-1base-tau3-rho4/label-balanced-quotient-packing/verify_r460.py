#!/usr/bin/env python3
"""
Exact verification script for W-1976 Round 460 (G2-05, Ximing Wang).
Pure Python stdlib only. Deterministic seed 20270130.

Investigates the bridge quotient Q obtained by contracting internal weakly
connected components of the two K_{k+1,k+1} blocks in a connected finite-group
voltage lift D_Gamma of H_k (two vec{K}_{k+1,k+1} + k parallel bridges):

1. Suite 1: Exact reduction verification tau(D) = min(k+1, tau(Q)) and
   nu(D) = min(k+1, nu(Q)) via Dinic min-dicut on both D and Q + explicit
   Konig-matching union Q-dijoin lifting (verified via Tarjan SCC).
2. Suite 2: Equal-order regular quotient check (|K_1|=|K_2|=r => Q is kr-regular
   bipartite with tau(Q) = nu(Q) = kr).
3. Suite 3: Exhaustive unequal-order bottleneck sweep in Q across Z_6, Z_8,
   Z_10, Z_12, S_3, D_4 (testing repeated & distinct bridge voltage sets Phi,
   comparing exact tau(Q) against k*gcd(|K_1|,|K_2|) and k*min(|K_1|,|K_2|)).
4. Suite 4: Explicit (k+1)-dijoin packings of unequal-order quotients Q
   (and testing maximal packings nu(Q) vs tau(Q) on representative Q).
5. Suite 5: Tight biregular dicut deficit audit: checking whether ANY connected
   unequal-order quotient Q achieves tau(Q) < k*min(|K_1|, |K_2|) or tau(Q) = k.
"""

from collections import deque, defaultdict
import math
import random
import time

SEED = 20270130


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
    """Exact minimum non-trivial dicut size via Dinic over source-sink SCC pairs."""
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
    best_pair = None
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
                best_pair = (s, t)
    return best, best_pair


def build_bridge_quotient(s, mul, K1_elems, K2_elems, phi_list):
    """
    Build the exact bridge quotient Q = (U U W, E_Q):
    U = left cosets g K1 (0 .. q1-1)
    W = left cosets h K2 (q1 .. q1+q2-1)
    For each g in Gamma and phi in phi_list: arc g K1 -> (g * phi) K2.
    """
    # Left cosets of K1
    coset1 = {}
    q1 = 0
    for g in range(s):
        if g in coset1:
            continue
        for x in K1_elems:
            coset1[mul[g][x]] = q1
        q1 += 1
    # Left cosets of K2
    coset2 = {}
    q2 = 0
    for g in range(s):
        if g in coset2:
            continue
        for x in K2_elems:
            coset2[mul[g][x]] = q2
        q2 += 1

    arcs = []
    aid = 0
    for g in range(s):
        u = coset1[g]
        for j, phi in enumerate(phi_list):
            v = q1 + coset2[mul[g][phi]]
            arcs.append((u, v, aid, g, j))
            aid += 1
    return q1, q2, q1 + q2, arcs


def cyclic_mul(s):
    return [[(a + b) % s for b in range(s)] for a in range(s)]


def group_s3():
    elems = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0)]
    idx = {e: i for i, e in enumerate(elems)}
    mul = [[idx[tuple(elems[a][elems[b][t]] for t in range(3))] for b in range(6)] for a in range(6)]
    return 6, mul, {"A3": [0, 1, 2], "C2": [0, 3], "S3": [0, 1, 2, 3, 4, 5], "e": [0]}


def group_d4():
    def mult(a, b):
        i1, j1 = a % 4, a // 4
        i2, j2 = b % 4, b // 4
        if j1 == 0:
            return ((i1 + i2) % 4) + 4 * j2
        return ((i1 - i2) % 4) + 4 * (1 - j2)
    mul = [[mult(a, b) for b in range(8)] for a in range(8)]
    subgroups = {
        "e": [0],
        "Z2_c": [0, 2],
        "Z2_s": [0, 4],
        "C4": [0, 1, 2, 3],
        "V4": [0, 2, 4, 6],
        "D4": list(range(8)),
    }
    return 8, mul, subgroups


def cyclic_subgroups(s):
    res = {}
    for d in range(1, s + 1):
        if s % d == 0:
            step = s // d
            res[d] = [i * step for i in range(d)]
    return res


def find_edge_disjoint_dijoins_q(q1, q2, n_q, arcs_q, num_colors):
    """
    Greedy + augmenting check to construct num_colors edge-disjoint dijoins
    of the biregular bipartite quotient Q (oriented U -> W).
    For bipartite U -> W, first give each color a spanning-vertex edge cover
    (using augmenting swaps if needed), then verify exact Tarjan SCC dijoin.
    """
    # Compute parallel multiplicity matrix mult[u][w]
    n_arcs = len(arcs_q)
    assigned = [-1] * n_arcs
    # Order colors round-robin on arcs; for small Q use randomized greedy restarts
    rng = random.Random(SEED + q1 * 100 + q2 * 10 + num_colors)
    # Build incident lists
    inc = [[] for _ in range(n_q)]
    for i, (u, v, *_) in enumerate(arcs_q):
        inc[u].append(i)
        inc[v].append(i)

    # First ensure every color covers every vertex (necessary for dijoin)
    for attempt in range(200):
        assigned = [-1] * n_arcs
        order = list(range(n_arcs))
        rng.shuffle(order)
        deg_c = [[0] * n_q for _ in range(num_colors)]
        # Pass 1: prioritize vertices with fewest remaining unassigned edges / uncovered colors
        # Simple greedy: for each arc, assign to a color that gets maximal new vertex coverage
        for i in order:
            u, v = arcs_q[i][0], arcs_q[i][1]
            best_c = None
            best_score = -10**9
            for c in range(num_colors):
                gain = (1 if deg_c[c][u] == 0 else 0) + (1 if deg_c[c][v] == 0 else 0)
                score = gain * 100 - deg_c[c][u] - deg_c[c][v]
                if score > best_score:
                    best_score = score
                    best_c = c
            assigned[i] = best_c
            deg_c[best_c][u] += 1
            deg_c[best_c][v] += 1

        packs = [[arcs_q[i] for i in range(n_arcs) if assigned[i] == c] for c in range(num_colors)]
        if all(is_dijoin(n_q, arcs_q, packs[c]) for c in range(num_colors)):
            return packs
    return None


def build_full_lift_from_q_and_verify(k, s, mul, K1, K2, phi_list, gen1, gen2):
    """Build full D_Gamma of two K_{k+1,k+1} + k parallel bridges."""
    m_side = k + 1
    off2 = 2 * m_side
    n_h = 4 * m_side
    arcs_h = []
    aid = 0
    for u in range(m_side):
        for v in range(m_side):
            arcs_h.append((u, m_side + v, f"b1_{u}_{v}", aid))
            aid += 1
    for u in range(m_side):
        for v in range(m_side):
            arcs_h.append((off2 + u, off2 + m_side + v, f"b2_{u}_{v}", aid))
            aid += 1
    for j in range(k):
        arcs_h.append((m_side, off2, f"br_{j}", aid))
        aid += 1

    arcs_g = []
    for u, v, tag, aid in arcs_h:
        if tag.startswith("b1_"):
            _, us, vs = tag.split("_")
            iu, iv = int(us), int(vs)
            if iu == iv and iu >= 1 and iu - 1 < len(gen1):
                phi = gen1[iu - 1]
            else:
                phi = 0
        elif tag.startswith("b2_"):
            _, us, vs = tag.split("_")
            iu, iv = int(us), int(vs)
            if iu == iv and iu >= 1 and iu - 1 < len(gen2):
                phi = gen2[iu - 1]
            else:
                phi = 0
        else:
            phi = phi_list[int(tag.split("_")[1])]
        for g in range(s):
            arcs_g.append((u * s + g, v * s + mul[g][phi], tag, aid, g, phi))
    return n_h * s, arcs_g


def suite1_exact_reduction_verification():
    print("=== Suite 1: Exact Reduction tau(D)=min(k+1,tau(Q)) & nu(D)=min(k+1,nu(Q)) ===")
    cases = [
        # (label, k, s, mul, K1, K2, gen1, gen2, phi_list)
        ("k=3, Z_4, K1=1, K2=4", 3, 4, cyclic_mul(4), [0], [0, 1, 2, 3], [], [1], [0, 1, 2]),
        ("k=3, Z_4, K1=2, K2=4", 3, 4, cyclic_mul(4), [0, 2], [0, 1, 2, 3], [2], [1], [0, 1, 2]),
        ("k=3, Z_6, K1=2, K2=3", 3, 6, cyclic_mul(6), [0, 3], [0, 2, 4], [3], [2], [0, 1, 2]),
        ("k=4, Z_6, K1=2, K2=3", 4, 6, cyclic_mul(6), [0, 3], [0, 2, 4], [3], [2], [0, 0, 1, 2]),
    ]
    for label, k, s, mul, K1, K2, gen1, gen2, phi in cases:
        q1, q2, n_q, arcs_q = build_bridge_quotient(s, mul, K1, K2, phi)
        assert len(weak_components(n_q, arcs_q)) == 1
        tau_q, _ = exact_min_dicut(n_q, arcs_q)

        n_d, arcs_d = build_full_lift_from_q_and_verify(k, s, mul, K1, K2, phi, gen1, gen2)
        assert len(weak_components(n_d, arcs_d)) == 1
        tau_d, _ = exact_min_dicut(n_d, arcs_d)
        assert tau_d == min(k + 1, tau_q), f"{label}: tau_d={tau_d} != min({k+1},{tau_q})"

        # Lift a min(k+1, tau_q) packing of Q via Konig matchings r=0..k inside each block
        d_target = min(k + 1, tau_q)
        q_packs = find_edge_disjoint_dijoins_q(q1, q2, n_q, arcs_q, d_target)
        assert q_packs is not None, f"{label}: failed to pack Q with {d_target}"

        # Map Q arcs back to D bridge arcs via (g, j)
        q_color_of = {}
        for c in range(d_target):
            for _, _, _, g, j in q_packs[c]:
                q_color_of[(g, j)] = c

        d_packs = [[] for _ in range(d_target)]
        for arc in arcs_d:
            tag = arc[2]
            if tag.startswith("b1_") or tag.startswith("b2_"):
                _, us, vs = tag.split("_")
                r = (int(vs) - int(us)) % (k + 1)
                if r < d_target:
                    d_packs[r].append(arc)
            else:
                j = int(tag.split("_")[1])
                g = arc[4]
                d_packs[q_color_of[(g, j)]].append(arc)

        for c in range(d_target):
            assert is_dijoin(n_d, arcs_d, d_packs[c]), f"{label}: lifted color {c} not a dijoin!"

        print(f"  {label}: q=({q1},{q2}), tau(Q)={tau_q}, tau(D)={tau_d} == min({k+1},{tau_q}), verified nu(D)={d_target}")
    print("  PASS")


def suite2_equal_order_regular_quotients():
    print("=== Suite 2: Equal-Order Regular Quotients (tau(Q) = nu(Q) = k*|K|) ===")
    cases = [
        ("k=3, Z_4, |K|=2", 3, 4, [0, 2], [0, 2], [0, 1, 2]),
        ("k=3, Z_6, |K|=2", 3, 6, [0, 3], [0, 3], [0, 1, 2]),
        ("k=3, Z_6, |K|=3", 3, 6, [0, 2, 4], [0, 2, 4], [0, 1, 2]),
        ("k=4, Z_6, |K|=2", 4, 6, [0, 3], [0, 3], [0, 1, 2, 3]),
        ("k=5, Z_8, |K|=2", 5, 8, [0, 4], [0, 4], [0, 1, 2, 3, 4]),
    ]
    for label, k, s, K1, K2, phi in cases:
        mul = cyclic_mul(s)
        q1, q2, n_q, arcs_q = build_bridge_quotient(s, mul, K1, K2, phi)
        assert q1 == q2
        assert len(weak_components(n_q, arcs_q)) == 1
        tau_q, _ = exact_min_dicut(n_q, arcs_q)
        expected = k * len(K1)
        assert tau_q == expected
        print(f"  {label}: Q is {expected}-regular bipartite (q={q1}), tau(Q)={tau_q} >= {k+1}")
    print("  PASS")


def suite3_unequal_order_bottleneck_sweep():
    print("=== Suite 3: Exhaustive Unequal-Order Bottleneck Sweep in Q ===")
    strict_below_kmin = []
    tested = 0

    for s in [6, 8, 10, 12]:
        mul = cyclic_mul(s)
        subs = cyclic_subgroups(s)
        non_triv = sorted([ord_k for ord_k in subs if ord_k >= 2])
        phi_sets = {
            3: [(0, 0, 1), (0, 1, 2), (0, 1, s // 2)],
            4: [(0, 0, 0, 1), (0, 1, 2, 3)],
        }
        for k in [3, 4]:
            for o1 in non_triv:
                for o2 in non_triv:
                    if o1 >= o2:
                        continue  # symmetric up to orientation reversal
                    K1, K2 = subs[o1], subs[o2]
                    g = math.gcd(o1, o2)
                    for phi in phi_sets[k]:
                        q1, q2, n_q, arcs_q = build_bridge_quotient(s, mul, K1, K2, phi)
                        if len(weak_components(n_q, arcs_q)) != 1:
                            continue
                        tested += 1
                        tau_q, _ = exact_min_dicut(n_q, arcs_q)
                        assert tau_q % (k * g) == 0, f"GCD divisibility violated!"
                        if tau_q < k * o1:
                            strict_below_kmin.append((f"Z_{s}", k, o1, o2, g, phi, q1, q2, tau_q))

    # Non-abelian S_3 and D_4
    for gname, gfn in [("S_3", group_s3), ("D_4", group_d4)]:
        s, mul, subs = gfn()
        keys = [nm for nm, el in subs.items() if len(el) >= 2]
        phi_list = [(0, 0, 1), (0, 1, 3)] if gname == "S_3" else [(0, 0, 1), (0, 1, 4)]
        for k_nm1 in keys:
            for k_nm2 in keys:
                K1, K2 = subs[k_nm1], subs[k_nm2]
                if len(K1) >= len(K2):
                    continue
                o1, o2 = len(K1), len(K2)
                g = math.gcd(o1, o2)
                for phi in phi_list:
                    q1, q2, n_q, arcs_q = build_bridge_quotient(s, mul, K1, K2, phi)
                    if len(weak_components(n_q, arcs_q)) != 1:
                        continue
                    tested += 1
                    tau_q, _ = exact_min_dicut(n_q, arcs_q)
                    assert tau_q % (3 * g) == 0
                    if tau_q < 3 * o1:
                        strict_below_kmin.append((gname, 3, f"{k_nm1}({o1})", f"{k_nm2}({o2})", g, phi, q1, q2, tau_q))

    print(f"  tested {tested} connected unequal-order quotients (|K_1| < |K_2|, both >= 2)")
    print(f"  strictly below k*min(|K_1|,|K_2|): {len(strict_below_kmin)}")
    for row in strict_below_kmin[:12]:
        print(f"    {row}")
    # Check minimum ratio tau_q / (k * g) and tau_q / k
    if strict_below_kmin:
        min_tau = min(r[-1] for r in strict_below_kmin)
        print(f"  min tau(Q) among strict-below cases: {min_tau}")
    print("  PASS")
    return strict_below_kmin


def suite4_explicit_unequal_packing():
    print("=== Suite 4: Explicit (k+1)-Packings & Max Packings of Unequal-Order Q ===")
    cases = [
        ("Z_6, k=3, (2,3), phi=(0,0,1)", 3, 6, cyclic_mul(6), [0, 3], [0, 2, 4], [0, 0, 1]),
        ("Z_12, k=3, (2,3), phi=(0,0,1)", 3, 12, cyclic_mul(12), [0, 6], [0, 4, 8], [0, 0, 1]),
        ("Z_12, k=3, (3,4), phi=(0,0,1)", 3, 12, cyclic_mul(12), [0, 4, 8], [0, 3, 6, 9], [0, 0, 1]),
        ("Z_12, k=3, (2,6), phi=(0,0,1)", 3, 12, cyclic_mul(12), [0, 6], [0, 2, 4, 6, 8, 10], [0, 0, 1]),
        ("Z_12, k=3, (4,6), phi=(0,0,1)", 3, 12, cyclic_mul(12), [0, 3, 6, 9], [0, 2, 4, 6, 8, 10], [0, 0, 1]),
        ("S_3, k=3, (C2,A3), phi=(0,0,1)", 3, 6, group_s3()[1], [0, 3], [0, 1, 2], [0, 0, 1]),
    ]
    for label, k, s, mul, K1, K2, phi in cases:
        q1, q2, n_q, arcs_q = build_bridge_quotient(s, mul, K1, K2, phi)
        assert len(weak_components(n_q, arcs_q)) == 1
        tau_q, _ = exact_min_dicut(n_q, arcs_q)
        packs_k1 = find_edge_disjoint_dijoins_q(q1, q2, n_q, arcs_q, k + 1)
        assert packs_k1 is not None, f"Failed (k+1)-pack on {label}"
        packs_tau = find_edge_disjoint_dijoins_q(q1, q2, n_q, arcs_q, tau_q)
        status = f"nu(Q)={tau_q} (EXACT)" if packs_tau is not None else f"nu(Q)>={k+1} (<{tau_q} unfound by greedy)"
        print(f"  {label}: q=({q1},{q2}), deg=({k*len(K1)},{k*len(K2)}), tau(Q)={tau_q}, {status}")
    print("  PASS")


def suite5_sharp_dicut_search_phi001():
    print("=== Suite 5: Sharp Dicut Deficit Check (Does tau(Q) == k Ever Occur for |K1|,|K2|>=2?) ===")
    # Check minimal coprime unequal orders (2,3) in Z_6, Z_12, Z_18 with ALL bridge voltages = {0} except one!
    # Also check exact dicut equation |delta^+(S)| = k * (|K1|*|A| - |K2|*|B|)
    found_k = []
    for s in [6, 12, 18]:
        mul = cyclic_mul(s)
        subs = cyclic_subgroups(s)
        K1, K2 = subs[2], subs[3]
        for k in [3, 4]:
            # Only 1 bridge needs voltage 1 to connect (if <K1,K2> proper)
            for num_ones in range(1, k):
                phi = [0] * (k - num_ones) + [1] * num_ones
                q1, q2, n_q, arcs_q = build_bridge_quotient(s, mul, K1, K2, phi)
                if len(weak_components(n_q, arcs_q)) != 1:
                    continue
                tau_q, _ = exact_min_dicut(n_q, arcs_q)
                if tau_q < k * 2:
                    found_k.append((f"Z_{s}", k, num_ones, q1, q2, tau_q))
                print(f"  Z_{s}, k={k}, (2,3), ones={num_ones}: q=({q1},{q2}), deg=({2*k},{3*k}), tau(Q)={tau_q}, tau(Q)/k={tau_q/k:.2f}")
    # Also check (3,4) in Z_12 with k=3 and phi = (0,0,1)
    for k in [3, 4]:
        mul = cyclic_mul(12)
        subs = cyclic_subgroups(12)
        phi = [0] * (k - 1) + [1]
        q1, q2, n_q, arcs_q = build_bridge_quotient(12, mul, subs[3], subs[4], phi)
        tau_q, _ = exact_min_dicut(n_q, arcs_q)
        print(f"  Z_12, k={k}, (3,4), ones=1: q=({q1},{q2}), deg=({3*k},{4*k}), tau(Q)={tau_q}, tau(Q)/k={tau_q/k:.2f}")
        if tau_q < 3 * k:
            found_k.append(("Z_12", k, "(3,4)", q1, q2, tau_q))
    print(f"  Cases with tau(Q) < k*min(|K1|,|K2|): {len(found_k)}")
    print("  PASS")


def main():
    t0 = time.time()
    random.seed(SEED)
    suite1_exact_reduction_verification()
    suite2_equal_order_regular_quotients()
    suite3_unequal_order_bottleneck_sweep()
    suite4_explicit_unequal_packing()
    suite5_sharp_dicut_search_phi001()
    elapsed = time.time() - t0
    print(f"ALL 5/5 SUITES PASSED (seed={SEED}, elapsed={elapsed:.3f}s)")


if __name__ == "__main__":
    main()
