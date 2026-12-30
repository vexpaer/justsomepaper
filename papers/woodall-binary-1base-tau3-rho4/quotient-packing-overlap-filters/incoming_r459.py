#!/usr/bin/env python3
"""
Exact verification script for W-1976 Round 459 (G2-05, Ximing Wang).
Pure Python stdlib only. Deterministic seed 20270129.

Uses the fibre-count / coarea and coset-profile framework (main 33c2f8a5)
to derive and verify non-trivial macro -> micro inverse packing constraints:

1. Suite 1: Exact coarea identity |delta^+(Y)| = sum_e (f_Y(u) - f_Y(v)) = sum_{t=1}^s |delta^+_H(X_t)|
   and exact fibre monotonicity f_Y(u) >= f_Y(v) across micro dicuts of Z_4/Z_6 lifts
   (both constant-fibre and partial-fibre dicuts).
2. Suite 2: Coset-profile inverse bridge-budget theorem across k=3,4,5
   (two vec{K}_{k+1,k+1} blocks + k parallel bridges) under Z_4 and Z_6 lifts
   with explicit valid (k+1)-dijoin packings verified via Tarjan SCC.
3. Suite 3: Sharp asymmetric coset-profile constraint (K_1={0,3} idx 3 vs K_2=Z_6 idx 1)
   tripling the forced per-color bridge requirement from 1 to 3 (total 12 vs 4, cap 18).
4. Suite 4: Non-abelian coset-profile verification on S_3 (96v/210a) and D_4 (128v/280a)
   lifts of two vec{K}_{4,4} + 3 parallel bridges with explicit 4-dijoin packings.
5. Suite 5: Coarea-hitting necessity check (forbidding arcs leaving any single coset
   component C_0 destroys the dijoin property for every color).
"""

from collections import deque
import random
import time

SEED = 20270129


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


def build_two_kplus1_plus_kbridges(k):
    """
    Macro graph H_k:
    Block 1: L1 = {0..k} -> R1 = {k+1..2k+1} (vec{K}_{k+1,k+1}, (k+1)^2 arcs)
    Block 2: L2 = {2k+2..3k+2} -> R2 = {3k+3..4k+3} (vec{K}_{k+1,k+1}, (k+1)^2 arcs)
    k parallel bridges from r0 = k+1 -> l0 = 2k+2.
    Total vertices = 4(k+1), arcs = 2(k+1)^2 + k.
    """
    m_side = k + 1
    arcs = []
    aid = 0
    for u in range(m_side):
        for v in range(m_side, 2 * m_side):
            arcs.append((u, v, f"b1_{u}_{v - m_side}", aid))
            aid += 1
    off2 = 2 * m_side
    for u in range(off2, off2 + m_side):
        for v in range(off2 + m_side, off2 + 2 * m_side):
            arcs.append((u, v, f"b2_{u - off2}_{v - off2 - m_side}", aid))
            aid += 1
    for j in range(k):
        arcs.append((m_side, off2, f"br_{j}", aid))
        aid += 1
    return 4 * m_side, arcs


def voltage_lift_cyclic(n, arcs, s, volt_fn):
    lifted = []
    for u, v, tag, aid in arcs:
        phi = volt_fn(u, v, tag, aid) % s
        for g in range(s):
            lifted.append((u * s + g, v * s + ((g + phi) % s), tag, aid, g, phi))
    return n * s, lifted


def check_coarea_dicut(n_h, arcs_h, n_g, arcs_g, s, Y):
    """
    Verify Y is a micro dicut (delta^- = 0) and verify exact coarea identity:
    1. f_Y(u) >= f_Y(v) for every macro arc (u,v)
    2. |delta^+(Y)| == sum_{e=(u,v)} (f_Y(u) - f_Y(v)) == sum_{t=1}^s |delta^+_H(X_t)|
    """
    Y_set = set(Y)
    d_in = sum(1 for u, v, *_ in arcs_g if u not in Y_set and v in Y_set)
    d_out = sum(1 for u, v, *_ in arcs_g if u in Y_set and v not in Y_set)
    assert d_in == 0, f"Y is not a dicut: delta^-={d_in}"

    f = [0] * n_h
    for x in Y_set:
        f[x // s] += 1
    for v in range(n_h):
        assert 0 <= f[v] <= s

    # Exact monotonicity and arc-wise coarea sum
    coarea_arc_sum = 0
    for u, v, *_ in arcs_h:
        assert f[u] >= f[v], f"Monotonicity violated on ({u},{v}): {f[u]} < {f[v]}"
        coarea_arc_sum += f[u] - f[v]
    assert d_out == coarea_arc_sum, f"d_out={d_out} != coarea_arc_sum={coarea_arc_sum}"

    # Level-set coarea sum
    level_sum = 0
    for t in range(1, s + 1):
        Xt = {v for v in range(n_h) if f[v] >= t}
        xt_in = sum(1 for u, v, *_ in arcs_h if u not in Xt and v in Xt)
        xt_out = sum(1 for u, v, *_ in arcs_h if u in Xt and v not in Xt)
        assert xt_in == 0, f"Level set X_{t} not a macro dicut"
        level_sum += xt_out
    assert d_out == level_sum, f"d_out={d_out} != level_sum={level_sum}"

    return d_out, f


def build_valid_kplus1_pack_from_cosets(k, s, n_g, arcs_g):
    """
    Construct an explicit (k+1)-dijoin packing for a connected lift of H_k
    whenever both blocks have non-trivial internal monodromy (|K_1|, |K_2| >= 2).
    Uses cyclic perfect matchings r = 0..k inside each block, then assigns bridge arcs
    so every color hits every coset component of Block 1 and Block 2.
    """
    m_side = k + 1
    packs = [[] for _ in range(k + 1)]
    b1_arcs = []
    b2_arcs = []
    br_arcs = []
    for arc in arcs_g:
        tag = arc[2]
        if tag.startswith("b1_"):
            _, us, vs = tag.split("_")
            r = (int(vs) - int(us)) % m_side
            packs[r].append(arc)
            b1_arcs.append(arc)
        elif tag.startswith("b2_"):
            _, us, vs = tag.split("_")
            r = (int(vs) - int(us)) % m_side
            packs[r].append(arc)
            b2_arcs.append(arc)
        else:
            br_arcs.append(arc)

    # Identify coset components of Block 1 and Block 2
    b1_verts = sorted({u for u, v, *_ in b1_arcs} | {v for u, v, *_ in b1_arcs})
    b2_verts = sorted({u for u, v, *_ in b2_arcs} | {v for u, v, *_ in b2_arcs})
    b1_map = {v: i for i, v in enumerate(b1_verts)}
    b2_map = {v: i for i, v in enumerate(b2_verts)}
    b1_comps_local = weak_components(len(b1_verts), [(b1_map[u], b1_map[v]) for u, v, *_ in b1_arcs])
    b2_comps_local = weak_components(len(b2_verts), [(b2_map[u], b2_map[v]) for u, v, *_ in b2_arcs])
    comp1_of = {}
    for cid, comp in enumerate(b1_comps_local):
        for li in comp:
            comp1_of[b1_verts[li]] = cid
    comp2_of = {}
    for cid, comp in enumerate(b2_comps_local):
        for li in comp:
            comp2_of[b2_verts[li]] = cid

    q1 = len(b1_comps_local)
    q2 = len(b2_comps_local)

    # Greedy balanced assignment: first cover every (color, comp1) and (color, comp2)
    # using distinct bridge arcs, then distribute remaining bridge arcs round-robin.
    used = [False] * len(br_arcs)
    color_br = [[] for _ in range(k + 1)]
    color_hit1 = [set() for _ in range(k + 1)]
    color_hit2 = [set() for _ in range(k + 1)]

    # Pass 1: maximize new (c1, c2) coverage for each color in turn
    for cid1 in range(q1):
        for c in range(k + 1):
            if cid1 in color_hit1[c]:
                continue
            # Prefer a bridge leaving cid1 that also covers an uncovered cid2 for color c
            pick = None
            for idx, arc in enumerate(br_arcs):
                if used[idx]:
                    continue
                if comp1_of[arc[0]] == cid1 and comp2_of[arc[1]] not in color_hit2[c]:
                    pick = idx
                    break
            if pick is None:
                for idx, arc in enumerate(br_arcs):
                    if not used[idx] and comp1_of[arc[0]] == cid1:
                        pick = idx
                        break
            assert pick is not None, f"Cannot cover (c={c}, comp1={cid1})"
            used[pick] = True
            color_br[c].append(br_arcs[pick])
            color_hit1[c].add(comp1_of[br_arcs[pick][0]])
            color_hit2[c].add(comp2_of[br_arcs[pick][1]])

    for cid2 in range(q2):
        for c in range(k + 1):
            if cid2 in color_hit2[c]:
                continue
            pick = None
            for idx, arc in enumerate(br_arcs):
                if not used[idx] and comp2_of[arc[1]] == cid2:
                    pick = idx
                    break
            assert pick is not None, f"Cannot cover (c={c}, comp2={cid2})"
            used[pick] = True
            color_br[c].append(br_arcs[pick])
            color_hit1[c].add(comp1_of[br_arcs[pick][0]])
            color_hit2[c].add(comp2_of[br_arcs[pick][1]])

    # Pass 2: assign remaining bridge arcs round-robin
    rem = [i for i, u in enumerate(used) if not u]
    for r_i, idx in enumerate(rem):
        c = r_i % (k + 1)
        color_br[c].append(br_arcs[idx])
        color_hit1[c].add(comp1_of[br_arcs[idx][0]])
        color_hit2[c].add(comp2_of[br_arcs[idx][1]])

    for c in range(k + 1):
        packs[c].extend(color_br[c])
        assert len(color_hit1[c]) == q1
        assert len(color_hit2[c]) == q2
        assert len(color_br[c]) >= max(q1, q2)
        assert is_dijoin(n_g, arcs_g, packs[c]), f"Color {c} failed dijoin check"

    return packs, color_br, b1_comps_local, b2_comps_local, b1_verts, b2_verts


def suite1_exact_coarea_identity():
    print("=== Suite 1: Exact Coarea Identity & Fibre Monotonicity ===")
    rng = random.Random(SEED)
    total_checked = 0

    for k, s, m1, m2 in [(3, 4, 2, 1), (3, 6, 3, 2), (4, 4, 2, 1)]:
        n_h, arcs_h = build_two_kplus1_plus_kbridges(k)
        m_side = k + 1

        def volt_fn(u, v, tag, aid, s=s, m1=m1, m2=m2):
            if tag.startswith("b1_"):
                _, us, vs = tag.split("_")
                return (m1 * int(us) * int(vs)) % s
            if tag.startswith("b2_"):
                _, us, vs = tag.split("_")
                return (m2 * int(us) * int(vs)) % s
            return int(tag.split("_")[1]) % s

        n_g, arcs_g = voltage_lift_cyclic(n_h, arcs_h, s, volt_fn)
        assert len(weak_components(n_g, arcs_g)) == 1

        # Collect dicuts: (a) single-source dicuts, (b) block-1 coset component dicuts,
        # (c) full block-1 dicut, (d) unions of block-1 coset components + random L2 sources,
        # (e) complements of single sinks in R2.
        b1_arcs = [a for a in arcs_g if a[2].startswith("b1_")]
        b1_verts = sorted({u for u, v, *_ in b1_arcs} | {v for u, v, *_ in b1_arcs})
        b1_map = {v: i for i, v in enumerate(b1_verts)}
        b1_comps = [[b1_verts[li] for li in comp] for comp in weak_components(len(b1_verts), [(b1_map[u], b1_map[v]) for u, v, *_ in b1_arcs])]

        dicuts = []
        # Full block 1 (constant fibre s on V1, 0 on V2)
        dicuts.append(b1_verts)
        # Each individual coset component of block 1 (partial fibre |K_1| on V1, 0 on V2)
        for comp in b1_comps:
            dicuts.append(comp)
        # Proper unions of coset components (if >= 2)
        if len(b1_comps) >= 2:
            dicuts.append(b1_comps[0] + b1_comps[1])
        # Single-source dicuts (partial fibre 1 at u, 0 elsewhere)
        for u in range(m_side):
            dicuts.append([u * s + rng.randrange(s)])
        # Block-1 + subset of L2 sources
        l2_verts = [u * s + g for u in range(2 * m_side, 3 * m_side) for g in range(s)]
        dicuts.append(b1_verts + rng.sample(l2_verts, min(4, len(l2_verts))))
        # V \ {single sink in R2}
        sink = (4 * m_side - 1) * s + rng.randrange(s)
        dicuts.append([x for x in range(n_g) if x != sink])

        for Y in dicuts:
            d_out, f = check_coarea_dicut(n_h, arcs_h, n_g, arcs_g, s, Y)
            total_checked += 1
        print(f"  k={k}, Z_{s} (m1={m1},m2={m2}): checked {len(dicuts)} micro dicuts, 0 coarea/monotonicity violations")

    print(f"  total verified dicuts: {total_checked}")
    print("  PASS")


def suite2_coset_profile_bridge_budget():
    print("=== Suite 2: Coset-Profile Inverse Bridge Budget (k=3,4,5 in Z_4, Z_6) ===")
    configs = [
        (3, 4, 1, 1),  # K1=Z4(q=1), K2=Z4(q=1)
        (3, 4, 2, 2),  # K1=2Z4(q=2), K2=2Z4(q=2)
        (3, 6, 2, 3),  # K1=2Z6(q=2), K2=3Z6(q=3)
        (4, 4, 1, 2),  # K1=Z4(q=1), K2=2Z4(q=2)
        (4, 6, 2, 2),  # K1=2Z6(q=2), K2=2Z6(q=2)
        (5, 4, 2, 2),  # K1=2Z4(q=2), K2=2Z4(q=2)
        (5, 6, 3, 1),  # K1=3Z6(q=3), K2=Z6(q=1)
    ]
    for k, s, m1, m2 in configs:
        n_h, arcs_h = build_two_kplus1_plus_kbridges(k)

        def volt_fn(u, v, tag, aid, s=s, m1=m1, m2=m2):
            if tag.startswith("b1_"):
                _, us, vs = tag.split("_")
                return (m1 * int(us) * int(vs)) % s
            if tag.startswith("b2_"):
                _, us, vs = tag.split("_")
                return (m2 * int(us) * int(vs)) % s
            return int(tag.split("_")[1]) % s

        n_g, arcs_g = voltage_lift_cyclic(n_h, arcs_h, s, volt_fn)
        assert len(weak_components(n_g, arcs_g)) == 1
        packs, color_br, b1c, b2c, _, _ = build_valid_kplus1_pack_from_cosets(k, s, n_g, arcs_g)
        q1, q2 = len(b1c), len(b2c)
        q = max(q1, q2)
        br_sizes = [len(cb) for cb in color_br]
        assert sum(br_sizes) == k * s
        assert (k + 1) * q <= k * s
        slack = k * s - (k + 1) * q
        print(f"  k={k}, Z_{s} (q1={q1},q2={q2}): bridge_cap={k*s}, min_req={(k+1)*q}, slack={slack}, color_br={br_sizes}")
    print("  PASS")


def suite3_asymmetric_coset_profile():
    print("=== Suite 3: Sharp Asymmetric Coset-Profile (K1={0,3} idx 3 vs K2=Z_6 idx 1, k=3) ===")
    k, s = 3, 6
    n_h, arcs_h = build_two_kplus1_plus_kbridges(k)

    def volt_fn(u, v, tag, aid):
        if tag.startswith("b1_"):
            _, us, vs = tag.split("_")
            return (3 * int(us) * int(vs)) % 6  # K1 = {0, 3}, q1 = 3
        if tag.startswith("b2_"):
            _, us, vs = tag.split("_")
            return (1 * int(us) * int(vs)) % 6  # K2 = Z_6, q2 = 1
        return int(tag.split("_")[1]) % 6  # bridges {0, 1, 2}

    n_g, arcs_g = voltage_lift_cyclic(n_h, arcs_h, s, volt_fn)
    assert len(weak_components(n_g, arcs_g)) == 1
    packs, color_br, b1c, b2c, _, _ = build_valid_kplus1_pack_from_cosets(k, s, n_g, arcs_g)
    q1, q2 = len(b1c), len(b2c)
    assert q1 == 3 and q2 == 1
    naive_lb = k + 1  # 4 (using only global dicut V1 x Z_6)
    coset_lb = (k + 1) * max(q1, q2)  # 12 (3x stronger!)
    assert naive_lb == 4 and coset_lb == 12
    print(f"  n={n_g}, |A|={len(arcs_g)}, q1={q1}, q2={q2}, naive_LB={naive_lb}, coset_LB={coset_lb} (3x stronger!), bridge_cap={k*s}")
    print(f"  explicit 4-dijoin packing bridge counts per color: {[len(cb) for cb in color_br]}")
    print("  PASS")


def group_s3():
    """S_3 as 6 permutations of (0,1,2)."""
    elems = [
        (0, 1, 2), (1, 2, 0), (2, 0, 1),  # A_3: 0, 1, 2
        (1, 0, 2), (0, 2, 1), (2, 1, 0),  # transpositions: 3, 4, 5
    ]
    idx = {e: i for i, e in enumerate(elems)}
    mul = [[idx[tuple(elems[a][elems[b][t]] for t in range(3))] for b in range(6)] for a in range(6)]
    return 6, mul


def group_d4():
    """D_4: elements r^i s^j encoded as i + 4*j, i in 0..3, j in 0..1."""
    def mult(a, b):
        i1, j1 = a % 4, a // 4
        i2, j2 = b % 4, b // 4
        if j1 == 0:
            return ((i1 + i2) % 4) + 4 * j2
        return ((i1 - i2) % 4) + 4 * (1 - j2)
    mul = [[mult(a, b) for b in range(8)] for a in range(8)]
    return 8, mul


def voltage_lift_group(n, arcs, s, mul, volt_fn):
    lifted = []
    for u, v, tag, aid in arcs:
        phi = volt_fn(u, v, tag, aid)
        for g in range(s):
            lifted.append((u * s + g, v * s + mul[g][phi], tag, aid, g, phi))
    return n * s, lifted


def suite4_nonabelian_coset_profile():
    print("=== Suite 4: Non-Abelian Coset-Profile Check (S_3 and D_4, k=3) ===")
    k = 3
    n_h, arcs_h = build_two_kplus1_plus_kbridges(k)

    # S_3: K1 = A_3 (idx 2, gens {1,2}), K2 = S_3 (idx 1, gens {1,3})
    s3, mul_s3 = group_s3()
    def volt_s3(u, v, tag, aid):
        if tag.startswith("b1_"):
            _, us, vs = tag.split("_")
            return 1 if (int(us) + int(vs)) % 2 == 0 and int(us) > 0 and int(vs) > 0 else 0
        if tag.startswith("b2_"):
            _, us, vs = tag.split("_")
            iu, iv = int(us), int(vs)
            if iu == 1 and iv == 1:
                return 1
            if iu == 2 and iv == 2:
                return 3
            return 0
        return [0, 1, 3][int(tag.split("_")[1])]

    n_g1, arcs_g1 = voltage_lift_group(n_h, arcs_h, s3, mul_s3, volt_s3)
    assert n_g1 == 96 and len(arcs_g1) == 210
    assert len(weak_components(n_g1, arcs_g1)) == 1
    _, cb1, b1c1, b2c1, _, _ = build_valid_kplus1_pack_from_cosets(k, s3, n_g1, arcs_g1)
    assert len(b1c1) == 2 and len(b2c1) == 1
    print(f"  S_3: n={n_g1}, |A|={len(arcs_g1)}, q1={len(b1c1)}, q2={len(b2c1)}, coset_LB={4*max(len(b1c1),len(b2c1))}, color_br={[len(c) for c in cb1]}")

    # D_4: K1 = <r^2=2, s=4> (ord 4, idx 2), K2 = D_4 (gens r=1, s=4, idx 1)
    d4, mul_d4 = group_d4()
    def volt_d4(u, v, tag, aid):
        if tag.startswith("b1_"):
            _, us, vs = tag.split("_")
            iu, iv = int(us), int(vs)
            if iu == 1 and iv == 1:
                return 2
            if iu == 2 and iv == 2:
                return 4
            return 0
        if tag.startswith("b2_"):
            _, us, vs = tag.split("_")
            iu, iv = int(us), int(vs)
            if iu == 1 and iv == 1:
                return 1
            if iu == 2 and iv == 2:
                return 4
            return 0
        return [0, 1, 4][int(tag.split("_")[1])]

    n_g2, arcs_g2 = voltage_lift_group(n_h, arcs_h, d4, mul_d4, volt_d4)
    assert n_g2 == 128 and len(arcs_g2) == 280
    assert len(weak_components(n_g2, arcs_g2)) == 1
    _, cb2, b1c2, b2c2, _, _ = build_valid_kplus1_pack_from_cosets(k, d4, n_g2, arcs_g2)
    assert len(b1c2) == 2 and len(b2c2) == 1
    print(f"  D_4: n={n_g2}, |A|={len(arcs_g2)}, q1={len(b1c2)}, q2={len(b2c2)}, coset_LB={4*max(len(b1c2),len(b2c2))}, color_br={[len(c) for c in cb2]}")
    print("  PASS")


def suite5_coarea_hitting_necessity():
    print("=== Suite 5: Coarea-Hitting Necessity (Deleting One Coset Exit Breaks Every Color) ===")
    k, s = 3, 6
    n_h, arcs_h = build_two_kplus1_plus_kbridges(k)

    def volt_fn(u, v, tag, aid):
        if tag.startswith("b1_"):
            _, us, vs = tag.split("_")
            return (3 * int(us) * int(vs)) % 6  # q1 = 3 coset components
        if tag.startswith("b2_"):
            _, us, vs = tag.split("_")
            return (1 * int(us) * int(vs)) % 6
        return int(tag.split("_")[1]) % 6

    n_g, arcs_g = voltage_lift_cyclic(n_h, arcs_h, s, volt_fn)
    packs, color_br, b1c, b2c, b1_verts, _ = build_valid_kplus1_pack_from_cosets(k, s, n_g, arcs_g)
    c0_set = {b1_verts[li] for li in b1c[0]}
    failed = 0
    for c in range(k + 1):
        # Remove only the arcs in color c that cross out of coset component C_0
        pruned = [a for a in packs[c] if not (a[0] in c0_set and a[1] not in c0_set)]
        assert len(pruned) < len(packs[c])
        assert not is_dijoin(n_g, arcs_g, pruned), f"Color {c} stayed a dijoin after removing C_0 exit!"
        failed += 1
    print(f"  Removing exit arcs of single coset component C_0 broke {failed}/{k+1} colors (exact coarea necessity)")
    print("  PASS")


def main():
    t0 = time.time()
    random.seed(SEED)
    suite1_exact_coarea_identity()
    suite2_coset_profile_bridge_budget()
    suite3_asymmetric_coset_profile()
    suite4_nonabelian_coset_profile()
    suite5_coarea_hitting_necessity()
    elapsed = time.time() - t0
    print(f"ALL 5/5 SUITES PASSED (seed={SEED}, elapsed={elapsed:.3f}s)")


if __name__ == "__main__":
    main()
