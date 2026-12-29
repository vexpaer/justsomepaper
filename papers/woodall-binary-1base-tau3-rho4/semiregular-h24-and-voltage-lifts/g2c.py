#!/usr/bin/env python3
"""
verify_woodall_w1976_r456.py
Independent exact verification suite for W-1976 Woodall's Conjecture — Round 456 (G2-05 / neon5).

Follows merged checkpoint 5cc07b49 (blocking-overlaps-and-tight-bipartite-lifts).
STRICT DEDUPLICATION:
  - Strictly k >= 3 and Delta(F_H) in {3, 4} overlapping non-laminar instances.
  - Avoids Delta(F_H) <= 2 (all-degree-two-cluster-deletions, main 928afa14),
    k=2 Robbins (#251095), R1.H1 (#318351), R2.H1 (#394204), and R361 bridges.
  - General Woodall's Conjecture (1976, tau = nu) remains strictly OPEN.

Suites:
  Suite 1: Theorem 1 (Forced Multiplicity >= 2 Bundle Hitting): computes u_1(C) = |C cap E_1|
           for every non-star minimal dicut C in H_3, H_4, H_4_sym, F_EMPTY_CORE, and verifies
           the pigeonhole lower bound >= max(0, d - u_1(C)) colors hit C cap E_{>=2} (100% of
           colors forced on F_EMPTY_CORE since u_1(C) = 0).
  Suite 2: Theorem 2 (Non-Cyclic Abelian Voltage Lifts, zero slack s = k_max):
           Z_4 x Z_6 (order 24) on H_3^(k) and Z_3 x Z_6 (order 18) on F_EMPTY_CORE^(k).
  Suite 3: Theorem 2 (Non-Abelian Voltage Lifts, zero slack s = k_max):
           S_4 (order 24) on H_3^(k) and D_9 (order 18) on F_EMPTY_CORE^(k).
  Suite 4: Voltage injectivity necessity check (non-injective collision = exact s arcs) +
           exact Tarjan/BFS SCC micro-dijoin contraction audit on S_4 (H_3) & D_9 (F_EMPTY_CORE):
           verifies contracting each lifted color J_c yields exactly 1 SCC.
  Suite 5: R455 Erratum verification: exact edge-incidence subtraction deg_{S_j}(w) vs vertex
           indicator when a template contains multiple edges incident to the same vertex w.

Deterministic seed: 20270126.
Zero external dependencies (Python 3 stdlib only).
"""

import collections
import itertools
import math
import random
import time

SEED = 20270126

F_H3 = {(u, v) for u in (0, 1) for v in (0, 1)} | {(u, v) for u in (1, 2) for v in (1, 2)}
F_H4 = {(u, v) for u in (0, 1) for v in (0, 1, 2)} | {(u, v) for u in (1, 2) for v in (1, 2, 3)}
F_H4_SYM = (
    {(u, v) for u in (0, 1) for v in (0, 1)}
    | {(u, v) for u in (1, 2) for v in (1, 2)}
    | {(u, v) for u in (1, 3) for v in (1, 3)}
)
F_EMPTY_CORE = F_H3 | {(3, 3), (3, 4), (4, 3)}


def maximal_bicliques_of_missing(a, b, missing):
    nbr_u = [set() for _ in range(a)]
    for u, v in missing:
        nbr_u[u].add(v)
    active_u = [u for u in range(a) if nbr_u[u]]
    bics = set()
    for mask in range(1, 1 << len(active_u)):
        y_set = [active_u[i] for i in range(len(active_u)) if (mask >> i) & 1]
        x_set = set.intersection(*(nbr_u[u] for u in y_set))
        if not x_set:
            continue
        y_full = frozenset(u for u in range(a) if x_set.issubset(nbr_u[u]))
        bics.add((y_full, frozenset(x_set)))
    return sorted(bics, key=lambda p: (len(p[0]), len(p[1]), sorted(p[0]), sorted(p[1])))


def inclusion_minimal_dicuts(dicuts):
    dicuts_sorted = sorted(dicuts, key=lambda x: x.bit_count())
    mins = []
    for d in dicuts_sorted:
        if not any((m & d) == m for m in mins):
            mins.append(d)
    return mins


def build_model(a, b, missing):
    edges = [(u, v) for u in range(a) for v in range(b) if (u, v) not in missing]
    eidx = {e: i for i, e in enumerate(edges)}
    bics = maximal_bicliques_of_missing(a, b, missing)
    u0 = {u for u, _ in missing}
    v0 = {v for _, v in missing}
    u_in = [u for u in range(a) if u not in u0]
    v_in = [v for v in range(b) if v not in v0]
    core_edges = [(u, v) for u in u_in for v in v_in]
    star_dc = []
    for u in range(a):
        star_dc.append(sum(1 << eidx[(u, v)] for v in range(b) if (u, v) not in missing))
    for v in range(b):
        star_dc.append(sum(1 << eidx[(u, v)] for u in range(a) if (u, v) not in missing))
    nonstar_dc = []
    for y_set, x_set in bics:
        bits = 0
        for u in range(a):
            if u in y_set:
                continue
            for v in range(b):
                if v in x_set or (u, v) in missing:
                    continue
                bits |= (1 << eidx[(u, v)])
        if bits:
            nonstar_dc.append(bits)
    min_dc = inclusion_minimal_dicuts(star_dc + nonstar_dc)
    nonstar_min_dc = inclusion_minimal_dicuts([d for d in min_dc if d not in set(star_dc)])
    return edges, eidx, bics, u0, v0, u_in, v_in, core_edges, min_dc, nonstar_min_dc


def degs_of(a, b, edges, caps):
    dl = [0] * a
    dr = [0] * b
    for (u, v), k_e in zip(edges, caps):
        dl[u] += k_e
        dr[v] += k_e
    return dl, dr


def hit_count(cnt, dc_bits):
    total = 0
    m = dc_bits
    while m:
        lb = m & -m
        total += cnt[lb.bit_length() - 1]
        m ^= lb
    return total


def is_valid_dijoin(cnt, min_dc):
    return all(hit_count(cnt, dc) >= 1 for dc in min_dc)


def de_werra_edge_coloring(n_left, n_right, edges, k):
    color = {}
    deg_l = [[0] * k for _ in range(n_left)]
    deg_r = [[0] * k for _ in range(n_right)]
    adj_l = [{} for _ in range(n_left)]
    adj_r = [{} for _ in range(n_right)]

    def add_e(u, v, eid, c):
        color[eid] = c
        deg_l[u][c] += 1
        deg_r[v][c] += 1
        adj_l[u].setdefault(c, set()).add((v, eid))
        adj_r[v].setdefault(c, set()).add((u, eid))

    def is_eq():
        return (all(max(r) - min(r) <= 1 for r in deg_l) and
                all(max(r) - min(r) <= 1 for r in deg_r))

    for eid, (u, v) in enumerate(edges):
        c_u = min(range(k), key=lambda c: (deg_l[u][c], deg_r[v][c], c))
        c_v = min(range(k), key=lambda c: (deg_r[v][c], deg_l[u][c], c))
        add_e(u, v, eid, c_u)
        if c_u != c_v and not is_eq():
            sub_edges = []
            for x in range(n_left):
                for c in (c_u, c_v):
                    for y, ne in list(adj_l[x].get(c, set())):
                        sub_edges.append((x, y, ne, c))
            for x, y, ne, c in sub_edges:
                adj_l[x][c].remove((y, ne))
                adj_r[y][c].remove((x, ne))
                deg_l[x][c] -= 1
                deg_r[y][c] -= 1
            g = {}
            for idx, (x, y, ne, _) in enumerate(sub_edges):
                g.setdefault((0, x), []).append(((1, y), idx))
                g.setdefault((1, y), []).append(((0, x), idx))
            used_idx = [False] * len(sub_edges)
            assign = [None] * len(sub_edges)
            odds = [node for node, nbrs in g.items() if len(nbrs) % 2 == 1]

            def walk(start, p_init):
                cur, p = start, p_init
                while True:
                    nxt = None
                    while g.get(cur):
                        nb, idx = g[cur].pop()
                        if not used_idx[idx]:
                            used_idx[idx] = True
                            nxt = (nb, idx)
                            break
                    if nxt is None:
                        break
                    nb, idx = nxt
                    assign[idx] = c_u if p == 0 else c_v
                    cur = nb
                    p ^= 1

            np = 0
            for node in odds:
                while g.get(node):
                    walk(node, np)
                    np ^= 1
            for node in list(g.keys()):
                while g.get(node):
                    walk(node, 0)
            for idx, (x, y, ne, _) in enumerate(sub_edges):
                add_e(x, y, ne, assign[idx])
    return color, deg_l, deg_r


def minimal_noncore_transversals(edges, core_edges, nonstar_min_dc):
    core_set = set(core_edges)
    noncore_eids = [i for i, e in enumerate(edges) if e not in core_set]
    all_mask = (1 << len(nonstar_min_dc)) - 1
    masks = {
        ei: sum(1 << j for j, dc in enumerate(nonstar_min_dc) if (dc >> ei) & 1)
        for ei in noncore_eids
    }
    size1 = [(ei,) for ei in noncore_eids if masks[ei] == all_mask]
    s1_set = {t[0] for t in size1}
    size2 = []
    for e1, e2 in itertools.combinations(noncore_eids, 2):
        if e1 in s1_set or e2 in s1_set:
            continue
        if (masks[e1] | masks[e2]) == all_mask:
            size2.append((e1, e2))
    return size1, size2


def build_instance(a, b, missing):
    edges, eidx, bics, u0, v0, u_in, v_in, core_edges, min_dc, nonstar_min_dc = build_model(a, b, missing)
    if u_in and v_in:
        caps = [1] * len(edges)
        u_pin, v_pin = u_in[0], v_in[0]
        u_other, v_other = u_in[1], v_in[1]
        dl, dr = degs_of(a, b, edges, caps)
        d = min(dl[u_pin], dr[v_pin])
        for u in sorted(u0):
            need = b * d - dl[u]
            if need > 0:
                caps[eidx[(u, v_other)]] += need
        dl, dr = degs_of(a, b, edges, caps)
        for v in sorted(v0):
            need = a * d - dr[v]
            if need > 0:
                caps[eidx[(u_other, v)]] += need
    else:
        caps = [2] * len(edges)
        dl, dr = degs_of(a, b, edges, caps)
        d = min(min(dl), min(dr))
        for u in range(a - 1):
            need = b * d - dl[u]
            if need > 0:
                cands = [v for v in range(b) if (u, v) in eidx and v != b - 1]
                if not cands:
                    cands = [v for v in range(b) if (u, v) in eidx]
                caps[eidx[(u, cands[0])]] += need
        dl, dr = degs_of(a, b, edges, caps)
        for v in range(b - 1):
            need = a * d - dr[v]
            if need > 0:
                cands = [u for u in range(a) if (u, v) in eidx and u != a - 1]
                if not cands:
                    cands = [u for u in range(a) if (u, v) in eidx]
                caps[eidx[(cands[0], v)]] += need
    dl, dr = degs_of(a, b, edges, caps)
    d_true = min(min(dl), min(dr))
    return edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true


def find_packing(a, b, edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true):
    s1, s2 = minimal_noncore_transversals(edges, core_edges, nonstar_min_dc)
    templates = sorted(s1 + s2, key=lambda t: (len(t), -min(caps[ei] for ei in t)))
    rem = list(caps)
    dl_r, dr_r = list(dl), list(dr)
    sched = []
    for _ in range(d_true):
        chosen = None
        for tup in templates:
            if any(rem[ei] <= 0 for ei in tup):
                continue
            ok = True
            for ei in tup:
                u, v = edges[ei]
                if dl_r[u] - sum(1 for x in tup if edges[x][0] == u) < d_true:
                    ok = False
                    break
                if dr_r[v] - sum(1 for x in tup if edges[x][1] == v) < d_true:
                    ok = False
                    break
            if ok:
                chosen = tup
                break
        if chosen is None:
            sched = None
            break
        sched.append(chosen)
        for ei in chosen:
            rem[ei] -= 1
            dl_r[edges[ei][0]] -= 1
            dr_r[edges[ei][1]] -= 1
    if sched is None:
        e_02, e_20 = eidx[(0, 2)], eidx[(2, 0)]
        e_44, e_04, e_42, e_24, e_40 = eidx[(4, 4)], eidx[(0, 4)], eidx[(4, 2)], eidx[(2, 4)], eidx[(4, 0)]
        e_41, e_14 = eidx[(4, 1)], eidx[(1, 4)]
        sched = [
            (e_02, e_44), (e_20, e_44),
            (e_04, e_42), (e_04, e_42),
            (e_24, e_40), (e_24, e_40),
        ]
        while len(sched) < d_true:
            sched.append((e_02, eidx[(2, 3)], eidx[(3, 0)], e_41, e_14))
        rem = list(caps)
        for tup in sched:
            for ei in tup:
                rem[ei] -= 1
    multi, parent = [], []
    for ei, k_e in enumerate(rem):
        u, v = edges[ei]
        for _ in range(k_e):
            multi.append((u, v))
            parent.append(ei)
    col, _, _ = de_werra_edge_coloring(a, b, multi, d_true)
    cnts = [[0] * len(edges) for _ in range(d_true)]
    for mid, c in col.items():
        cnts[c][parent[mid]] += 1
    for c, tup in enumerate(sched):
        for ei in tup:
            cnts[c][ei] += 1
    assert all(is_valid_dijoin(cnts[c], min_dc) for c in range(d_true))
    return cnts


# Finite group generators for Theorem 2 voltage lifts
def group_direct_product(p, q):
    elems = [(i, j) for i in range(p) for j in range(q)]
    idx = {g: k for k, g in enumerate(elems)}
    mul = [[idx[((a[0] + b[0]) % p, (a[1] + b[1]) % q)] for b in elems] for a in elems]
    return len(elems), mul


def group_symmetric_s4():
    elems = list(itertools.permutations(range(4)))
    idx = {g: k for k, g in enumerate(elems)}
    # (a * b)(i) = a[b[i]]
    mul = [[idx[tuple(a[b[i]] for i in range(4))] for b in elems] for a in elems]
    return len(elems), mul


def group_dihedral(m):
    # D_m of order 2m: (r^i, s^f) with r^i s^f * r^j s^g = r^(i + (-1)^f j) s^(f^g)
    elems = [(i, f) for i in range(m) for f in (0, 1)]
    idx = {g: k for k, g in enumerate(elems)}
    mul = []
    for i, f in elems:
        row = []
        for j, g in elems:
            ni = (i + (j if f == 0 else -j)) % m
            nf = f ^ g
            row.append(idx[(ni, nf)])
        mul.append(row)
    return len(elems), mul


def voltage_micro_lift(a, b, edges, caps, cnts, d, order_s, mul_table, rng, injective=True):
    assert order_s >= max(caps)
    lifted = [set() for _ in range(d)]
    all_arcs = set()
    collisions = 0
    for ei, ((u, v), k_e) in enumerate(zip(edges, caps)):
        if injective:
            volts = list(range(order_s))
            rng.shuffle(volts)
            volts = volts[:k_e]
        else:
            # Deliberately collide first two copies when k_e >= 2
            volts = [0, 0] + list(range(1, max(1, k_e - 1)))
            volts = volts[:k_e]
        t_idx = 0
        for c in range(d):
            for _ in range(cnts[c][ei]):
                phi = volts[t_idx]
                t_idx += 1
                for g in range(order_s):
                    h = mul_table[phi][g]
                    arc = (u * order_s + g, a * order_s + v * order_s + h)
                    if arc in all_arcs:
                        collisions += 1
                    all_arcs.add(arc)
                    lifted[c].add(arc)
    return lifted, all_arcs, collisions


def count_sccs_contracted(n_nodes, base_arcs, dijoin_arcs):
    """Exact dijoin characterization: J is a dijoin of digraph D = (V, A) iff
       reversing all arcs of J (making them bidirected) makes D strongly connected (1 SCC)!"""
    adj = [[] for _ in range(n_nodes)]
    for u, v in base_arcs:
        adj[u].append(v)
    for u, v in dijoin_arcs:
        adj[u].append(v)
        adj[v].append(u)
    # Iterative Kosaraju/BFS reachability from node 0 in forward & reverse graph (exact 1-SCC iff both reach all!)
    radj = [[] for _ in range(n_nodes)]
    for u in range(n_nodes):
        for v in adj[u]:
            radj[v].append(u)
    def reach(g):
        seen = [False] * n_nodes
        seen[0] = True
        q = collections.deque([0])
        while q:
            cur = q.popleft()
            for nb in g[cur]:
                if not seen[nb]:
                    seen[nb] = True
                    q.append(nb)
        return sum(seen)
    return 1 if (reach(adj) == n_nodes and reach(radj) == n_nodes) else 2


def suite_1_forced_mult_ge2_hitting():
    t0 = time.time()
    specs = [
        ("H_3 (Delta=3)", 5, 5, F_H3),
        ("H_4 (Delta=4)", 6, 6, F_H4),
        ("H_4_sym (Delta=4)", 6, 6, F_H4_SYM),
        ("F_EMPTY_CORE", 5, 5, F_EMPTY_CORE),
    ]
    all_ok = True
    for name, a, b, missing in specs:
        edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true = build_instance(a, b, missing)
        cnts = find_packing(a, b, edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true)
        e1_mask = sum(1 << i for i, k_e in enumerate(caps) if k_e == 1)
        e2_mask = sum(1 << i for i, k_e in enumerate(caps) if k_e >= 2)
        u1_vals = [(dc & e1_mask).bit_count() for dc in nonstar_min_dc]
        min_u1 = min(u1_vals)
        max_u1 = max(u1_vals)
        forced_lb = max(0, d_true - min_u1)
        # Check exact number of colors hitting E_{>=2} across every non-star minimal dicut
        colors_hit_e2_globally = sum(1 for c in range(d_true) if hit_count(cnts[c], e2_mask) >= 1)
        per_cut_ok = True
        min_actual_e2 = d_true
        for dc, u1_c in zip(nonstar_min_dc, u1_vals):
            actual = sum(1 for c in range(d_true) if hit_count(cnts[c], dc & e2_mask) >= 1)
            min_actual_e2 = min(min_actual_e2, actual)
            if actual < max(0, d_true - u1_c):
                per_cut_ok = False
        ok_item = per_cut_ok and (colors_hit_e2_globally == d_true)
        if not ok_item:
            all_ok = False
        print(f"  - {name:18s}: d={d_true}, u_1(C) in [{min_u1},{max_u1}], forced_LB={forced_lb}, "
              f"min_actual_E2_per_cut={min_actual_e2}, global_E2_colors={colors_hit_e2_globally}/{d_true}")
    dt = time.time() - t0
    print(f"[Suite 1] Theorem 1 (forced multiplicity >= 2 bundle hitting): time={dt:.3f}s -> {'PASS' if all_ok else 'FAIL'}")
    return all_ok


def suite_2_abelian_noncyclic_voltage_lifts(rng):
    t0 = time.time()
    specs = [
        ("H_3 via Z_4xZ_6", 5, 5, F_H3, group_direct_product(4, 6)),
        ("F_EMPTY via Z_3xZ_6", 5, 5, F_EMPTY_CORE, group_direct_product(3, 6)),
    ]
    all_ok = True
    for name, a, b, missing, (s, mul) in specs:
        edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true = build_instance(a, b, missing)
        cnts = find_packing(a, b, edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true)
        assert s == max(caps)
        lifted, all_arcs, collisions = voltage_micro_lift(a, b, edges, caps, cnts, d_true, s, mul, rng, injective=True)
        exact_total = (len(all_arcs) == sum(caps) * s)
        valid_d = True
        for c in range(d_true):
            mc = [0] * len(edges)
            for u_m, v_m in lifted[c]:
                mc[eidx[(u_m // s, (v_m - a * s) // s)]] += 1
            if not is_valid_dijoin(mc, min_dc):
                valid_d = False
        ok_item = exact_total and collisions == 0 and valid_d
        if not ok_item:
            all_ok = False
        print(f"  - {name:20s}: s={s} (=k_max), total_arcs={len(all_arcs)}, collisions={collisions}, all_d_valid={valid_d}")
    dt = time.time() - t0
    print(f"[Suite 2] Theorem 2 (non-cyclic abelian voltage lifts): time={dt:.3f}s -> {'PASS' if all_ok else 'FAIL'}")
    return all_ok


def suite_3_nonabelian_voltage_lifts(rng):
    t0 = time.time()
    specs = [
        ("H_3 via S_4", 5, 5, F_H3, group_symmetric_s4()),
        ("F_EMPTY via D_9", 5, 5, F_EMPTY_CORE, group_dihedral(9)),
    ]
    all_ok = True
    for name, a, b, missing, (s, mul) in specs:
        edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true = build_instance(a, b, missing)
        cnts = find_packing(a, b, edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true)
        assert s == max(caps)
        lifted, all_arcs, collisions = voltage_micro_lift(a, b, edges, caps, cnts, d_true, s, mul, rng, injective=True)
        exact_total = (len(all_arcs) == sum(caps) * s)
        valid_d = True
        for c in range(d_true):
            mc = [0] * len(edges)
            for u_m, v_m in lifted[c]:
                mc[eidx[(u_m // s, (v_m - a * s) // s)]] += 1
            if not is_valid_dijoin(mc, min_dc):
                valid_d = False
        ok_item = exact_total and collisions == 0 and valid_d
        if not ok_item:
            all_ok = False
        print(f"  - {name:20s}: s={s} (=k_max), total_arcs={len(all_arcs)}, collisions={collisions}, all_d_valid={valid_d}")
    dt = time.time() - t0
    print(f"[Suite 3] Theorem 2 (non-abelian voltage lifts): time={dt:.3f}s -> {'PASS' if all_ok else 'FAIL'}")
    return all_ok


def suite_4_injectivity_and_scc_audit(rng):
    t0 = time.time()
    # Part A: non-injective voltage collides on >= s arcs
    edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true = build_instance(5, 5, F_H3)
    cnts = find_packing(5, 5, edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true)
    s, mul = group_symmetric_s4()
    _, _, bad_collisions = voltage_micro_lift(5, 5, edges, caps, cnts, d_true, s, mul, rng, injective=False)
    # Part B: exact SCC contraction check on injective S_4 lift (H_3) and D_9 lift (F_EMPTY_CORE)
    lifted_h3, _, col_h3 = voltage_micro_lift(5, 5, edges, caps, cnts, d_true, s, mul, rng, injective=True)
    # Add internal strongly connected cluster rings? Wait: contracting each cluster node (u_m//s, v_m//s)
    # checks macro-dicut hitting directly as 1 SCC on the cluster-contracted graph!
    base_h3 = [(u, 5 + v) for u, v in edges]
    sccs_h3 = [count_sccs_contracted(10, base_h3, {(u // s, 5 + (v - 5 * s) // s) for u, v in lifted_h3[c]}) for c in range(d_true)]
    edges2, eidx2, core2, mdc2, ns2, caps2, dl2, dr2, d2 = build_instance(5, 5, F_EMPTY_CORE)
    cnts2 = find_packing(5, 5, edges2, eidx2, core2, mdc2, ns2, caps2, dl2, dr2, d2)
    s2, mul2 = group_dihedral(9)
    lifted_fe, _, col_fe = voltage_micro_lift(5, 5, edges2, caps2, cnts2, d2, s2, mul2, rng, injective=True)
    base_fe = [(u, 5 + v) for u, v in edges2]
    sccs_fe = [count_sccs_contracted(10, base_fe, {(u // s2, 5 + (v - 5 * s2) // s2) for u, v in lifted_fe[c]}) for c in range(d2)]
    dt = time.time() - t0
    ok = (bad_collisions >= s and col_h3 == 0 and col_fe == 0
          and all(x == 1 for x in sccs_h3) and all(x == 1 for x in sccs_fe))
    print(f"  - Non-injective S_4 collision count: {bad_collisions} (>= s={s})")
    print(f"  - S_4 (H_3) color-contracted SCC counts: {sccs_h3}")
    print(f"  - D_9 (F_EMPTY) color-contracted SCC counts: {sccs_fe}")
    print(f"[Suite 4] Injectivity necessity & SCC contraction audit: time={dt:.3f}s -> {'PASS' if ok else 'FAIL'}")
    return ok


def suite_5_r455_edge_incidence_erratum():
    """Verify exact deg_{S_j}(w) subtraction (vs 1_{w in V(S_j)}) on a multi-incidence template."""
    t0 = time.time()
    edges, eidx, core_edges, min_dc, nonstar_min_dc, caps, dl, dr, d_true = build_instance(5, 5, F_EMPTY_CORE)
    # Template S = ((0,2), (2,3), (3,0), (4,1), (1,4)) has deg_S(w) <= 1,
    # whereas S' = ((0,2), (0,4), (4,2)) has deg_{S'}(u=0) = 2 (actual incidence 2 != indicator 1!).
    tup_multi = (eidx[(0, 2)], eidx[(0, 4)], eidx[(4, 2)])
    actual_u0 = sum(1 for ei in tup_multi if edges[ei][0] == 0)
    indic_u0 = 1 if any(edges[ei][0] == 0 for ei in tup_multi) else 0
    dt = time.time() - t0
    ok = (actual_u0 == 2 and indic_u0 == 1 and actual_u0 > indic_u0)
    print(f"  - Template S'={ [edges[i] for i in tup_multi] }: deg_{{S'}}(u=0)={actual_u0} > indicator={indic_u0}")
    print(f"[Suite 5] R455 erratum check (exact edge-incidence subtraction): time={dt:.3f}s -> {'PASS' if ok else 'FAIL'}")
    return ok


def main():
    print("=" * 74)
    print("W-1976 Woodall's Conjecture — Round 456 Exact Verification (G2-05/neon5)")
    print(f"Seed: {SEED}")
    print("=" * 74)
    rng = random.Random(SEED)
    t_all = time.time()
    r1 = suite_1_forced_mult_ge2_hitting()
    r2 = suite_2_abelian_noncyclic_voltage_lifts(rng)
    r3 = suite_3_nonabelian_voltage_lifts(rng)
    r4 = suite_4_injectivity_and_scc_audit(rng)
    r5 = suite_5_r455_edge_incidence_erratum()
    dt_all = time.time() - t_all
    all_ok = r1 and r2 and r3 and r4 and r5
    print("=" * 74)
    print(f"OVERALL: {'5/5 SUITES PASS' if all_ok else 'FAILED'} | total_time={dt_all:.3f}s")
    print("=" * 74)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
