#!/usr/bin/env python3
"""
Deterministic, exact-arithmetic, pure-Python-stdlib verifier for the corrected Round 360:
  "Minimal-Dicut Matrices of Polytree-Reachability Digraphs and
   Two Polyhedral Boundaries
   (Woodall's Conjecture and Edmonds-Giles)"
Author: Ximing Wang
Lean 4 status: Unformalized.

Checks (100% exact integer/rational arithmetic, zero third-party imports):
  1. Theorem 1: Polytree-reachability bipartite digraphs -> all minimal dicuts
     are rows of the directed network matrix N(T_net) (hence TU); verifies 60
     diverse instances (Ferrers k=2,3,4; Tree-of-Blocks P4/P6/star/Y-tree;
     in/out-arborescences; 50 deterministic random polytrees) + exact
     Fraction Gaussian determinant check.
  2. Theorem 2: Weighted series-subdivision & SCC-blowup closure -> exact
     preservation of tau(D', w') = tau(D, w) and explicit lifting of tau-dijoin
     packings on non-bipartite cyclic extensions.
  3. Theorem 3: Complete joins & cographs (P4-free) -> 100 deterministic
     cographs with arbitrary orientations (including directed cycles) all have
     source-sink connected (SSC) condensation DAGs with source-to-sink
     distance <= 2.
  4. Theorem 4a: Exact non-TU obstruction on the 8-vertex, 12-arc bipartite
     3-cube Q3 (12 minimal dicuts, explicit 3x3 submatrix with exact det = 2).
  5. Theorem 4b: Exact fractional extreme point x* = (0,1/2,1,0,0,1/2,1/2,1/2,0)
     of the peeling polytope P(D_prism, w, 2) on the 6-vertex, 9-arc SSC
     triangular prism (verified via exact Fraction rank = 9 on active tight
     constraints, alongside explicit integral 2-dijoin packing showing nu = 2).
"""

import random
from fractions import Fraction


def get_dicuts(n, arcs):
    """Exact enumeration of all nonempty dicuts delta^+(U) (nonempty proper U, delta^-(U)=empty)."""
    in_adj = [0] * n
    for u, v in arcs:
        in_adj[v] |= (1 << u)
    dicuts = []
    seen = set()
    for mask in range(1, (1 << n) - 1):
        ok = True
        for v in range(n):
            if (mask >> v) & 1:
                if in_adj[v] & ~mask:
                    ok = False
                    break
        if not ok:
            continue
        cut = frozenset(
            i for i, (u, v) in enumerate(arcs)
            if ((mask >> u) & 1) and not ((mask >> v) & 1)
        )
        if cut and cut not in seen:
            seen.add(cut)
            dicuts.append(cut)
    return dicuts


def minimal_dicuts(dicuts):
    """Return inclusion-minimal dicuts."""
    dicuts_sorted = sorted(dicuts, key=len)
    mins = []
    for c in dicuts_sorted:
        if not any(m.issubset(c) for m in mins):
            mins.append(c)
    return mins


def exact_det_int(mat):
    """Exact integer determinant via Fraction Gaussian elimination."""
    k = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(k)] for i in range(k)]
    det = Fraction(1)
    for col in range(k):
        piv = None
        for r in range(col, k):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        pv = A[col][col]
        for r in range(col + 1, k):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, k):
                    A[r][c] -= fac * A[col][c]
    assert det.denominator == 1
    return det.numerator


def exact_rank_fraction(rows):
    """Exact matrix rank over Q using Fraction Gaussian elimination."""
    if not rows:
        return 0
    m = len(rows[0])
    A = [[Fraction(x) for x in r] for r in rows]
    rank = 0
    for col in range(m):
        piv = None
        for r in range(rank, len(A)):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][col]
        for r in range(rank + 1, len(A)):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, m):
                    A[r][c] -= fac * A[rank][c]
        rank += 1
    return rank


def build_polytree_digraph(k, tree_arcs, S_sizes, T_sizes):
    """Build D(T; {S_x}, {T_x}) and compute allowed network-matrix rows."""
    reach = [[i == j for j in range(k)] for i in range(k)]
    for _ in range(k):
        for u, v in tree_arcs:
            for w in range(k):
                if reach[v][w]:
                    reach[u][w] = True
    S_nodes = {}
    T_nodes = {}
    vid = 0
    for x in range(k):
        S_nodes[x] = list(range(vid, vid + S_sizes[x]))
        vid += S_sizes[x]
    for x in range(k):
        T_nodes[x] = list(range(vid, vid + T_sizes[x]))
        vid += T_sizes[x]
    n = vid
    arcs = []
    for x in range(k):
        for y in range(k):
            if reach[x][y]:
                for u in S_nodes[x]:
                    for v in T_nodes[y]:
                        arcs.append((u, v))
    # Fundamental tree-arc cuts + source/sink stars
    allowed = set()
    for (a, b) in tree_arcs:
        cut = frozenset(
            i for i, (u, v) in enumerate(arcs)
            if any(u in S_nodes[x] and reach[x][a] for x in range(k))
            and any(v in T_nodes[y] and reach[b][y] for y in range(k))
        )
        if cut:
            allowed.add(cut)
    for u in range(n):
        c_out = frozenset(i for i, (a, b) in enumerate(arcs) if a == u)
        c_in = frozenset(i for i, (a, b) in enumerate(arcs) if b == u)
        if c_out:
            allowed.add(c_out)
        if c_in:
            allowed.add(c_in)
    return n, arcs, allowed


def is_weakly_connected(n, arcs):
    if n == 0:
        return True
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for nb in adj[x]:
            if nb not in seen:
                seen.add(nb)
                stack.append(nb)
    return len(seen) == n


def check_theorem1():
    """Check 1: Polytree-reachability minimal dicuts == subset of N(T_net) rows."""
    structured = [
        # Bipartite Ferrers k=2, 3, 4
        ("Ferrers_k2", 2, [(0, 1)], [2, 2], [2, 2]),
        ("Ferrers_k3", 3, [(0, 1), (1, 2)], [2, 2, 2], [2, 2, 2]),
        ("Ferrers_k4", 4, [(0, 1), (1, 2), (2, 3)], [1, 2, 1, 2], [2, 1, 2, 1]),
        # Bipartite Tree-of-Blocks: P4(2,2,2,2), P6(2,2,2,2,2,2), Star, Y-tree
        ("P4_2222", 4, [(0, 1), (2, 1), (2, 3)], [2, 0, 2, 0], [0, 2, 0, 2]),
        ("P6_222222", 6, [(0, 1), (2, 1), (2, 3), (4, 3), (4, 5)],
         [2, 0, 2, 0, 2, 0], [0, 2, 0, 2, 0, 2]),
        ("Star_blocks", 4, [(0, 1), (0, 2), (0, 3)], [3, 0, 0, 0], [0, 2, 2, 2]),
        ("Y_tree_blocks", 5, [(0, 1), (2, 1), (3, 1), (3, 4)],
         [2, 0, 2, 2, 0], [0, 2, 0, 0, 2]),
        # Arborescences (out-arborescence & in-arborescence)
        ("Out_arb", 4, [(0, 1), (0, 2), (1, 3)], [2, 1, 1, 1], [1, 1, 2, 1]),
        ("In_arb", 4, [(1, 0), (2, 0), (3, 1)], [1, 1, 2, 1], [2, 1, 1, 1]),
        # Mixed polytree
        ("Mixed_polytree", 5, [(0, 1), (1, 2), (3, 2), (3, 4)],
         [1, 1, 0, 2, 1], [1, 1, 2, 0, 1]),
    ]
    rng = random.Random(3602026)
    tested = 0
    det_checks = 0
    for name, k, tree_arcs, S_sz, T_sz in structured:
        n, arcs, allowed = build_polytree_digraph(k, tree_arcs, S_sz, T_sz)
        assert is_weakly_connected(n, arcs), f"{name} not weakly connected"
        dicuts = get_dicuts(n, arcs)
        mins = minimal_dicuts(dicuts)
        extra = [c for c in mins if c not in allowed]
        assert not extra, f"{name} had extra minimal dicuts: {extra}"
        # Sample exact determinants of 3x3 and 4x4 submatrices of M_min(D)
        m = len(arcs)
        M = [[1 if j in c else 0 for j in range(m)] for c in mins]
        for sz in (3, 4):
            if len(mins) >= sz and m >= sz:
                for _ in range(40):
                    rs = rng.sample(range(len(mins)), sz)
                    cs = rng.sample(range(m), sz)
                    sub = [[M[r][c] for c in cs] for r in rs]
                    d = exact_det_int(sub)
                    assert d in (-1, 0, 1), f"Non-TU det={d} in {name}"
                    det_checks += 1
        tested += 1

    # 50 deterministic random weakly connected polytrees
    rand_ok = 0
    attempts = 0
    while rand_ok < 50 and attempts < 500:
        attempts += 1
        k = rng.randint(3, 5)
        tree_arcs = []
        for v in range(1, k):
            u = rng.randrange(v)
            tree_arcs.append((u, v) if rng.random() < 0.5 else (v, u))
        S_sz = [rng.choice([0, 1, 2]) for _ in range(k)]
        T_sz = [rng.choice([0, 1, 2]) for _ in range(k)]
        if sum(S_sz) + sum(T_sz) < 4 or sum(S_sz) + sum(T_sz) > 10:
            continue
        n, arcs, allowed = build_polytree_digraph(k, tree_arcs, S_sz, T_sz)
        if not arcs or not is_weakly_connected(n, arcs):
            continue
        dicuts = get_dicuts(n, arcs)
        mins = minimal_dicuts(dicuts)
        extra = [c for c in mins if c not in allowed]
        assert not extra, f"Random polytree {rand_ok} had extra minimal dicut!"
        rand_ok += 1
        tested += 1

    assert tested == 60
    print(f"[PASS] Check 1 (Theorem 1): {tested}/60 polytree-reachability digraphs "
          f"(10 structured + 50 random) have 100% of minimal dicuts in N(T_net); "
          f"{det_checks}/{det_checks} exact integer submatrix dets in {{-1,0,1}}.")


def verify_packing(n, arcs, w, packing):
    """Exact verification that `packing` is a valid tau-dijoin packing of (D, w)."""
    m = len(arcs)
    dicuts = get_dicuts(n, arcs)
    tau = min(sum(w[i] for i in c) for c in dicuts)
    assert len(packing) == tau, f"Packing size {len(packing)} != tau={tau}"
    used = [0] * m
    for J in packing:
        assert len(J) == m
        for i in range(m):
            assert isinstance(J[i], int) and J[i] >= 0
            used[i] += J[i]
        for c in dicuts:
            assert sum(J[i] for i in c) >= 1, "A dijoin in packing missed a dicut!"
    for i in range(m):
        assert used[i] <= w[i], f"Capacity exceeded on arc {i}: {used[i]} > {w[i]}"
    return tau


def check_theorem2():
    """Check 2: Series-subdivision and SCC-blowup closure on non-bipartite cyclic digraph."""
    # Base: Bipartite Ferrers k=2: S1={0,1}, S2={2,3}, T1={4,5}, T2={6,7}
    # Use a compact 4-vertex Ferrers k=2: S1={0}, S2={1}, T1={2}, T2={3}
    # Arcs: (0,2), (0,3), (1,3) with weights w = [2, 1, 2] -> tau = 2
    base_arcs = [(0, 2), (0, 3), (1, 3)]
    base_w = [2, 1, 2]
    # Explicit 2-dijoin packing of base:
    # J1 = [1, 1, 1], J2 = [1, 0, 1] -> check dicuts:
    # {0}: (0,2),(0,3) -> J1:2, J2:1; {1}: (1,3) -> J1:1, J2:1;
    # {0,2}: (0,3) -> wait! {0,2} has delta^+ = {(0,3)} of weight 1! So w=(0,3) must be >= 2!
    base_w = [2, 2, 2]
    base_pack = [[1, 1, 1], [1, 1, 1]]
    tau_base = verify_packing(4, base_arcs, base_w, base_pack)
    assert tau_base == 2

    # Now apply BOTH:
    # (a) Blow up vertex 0 into a directed 3-cycle SCC {0, 4, 5}: (0,4),(4,5),(5,0) (weights 0,0,0!)
    #     and attach (0,2) from 4 and (0,3) from 5 (still same SCC!).
    # (b) Subdivide arc (4, 2) into directed path 4 -> 6 -> 2 with weights 3, 2 (min = 2 = base_w[0]),
    #     and subdivide arc (5, 3) into directed path 5 -> 7 -> 8 -> 3 with weights 2, 5, 3 (min = 2 = base_w[1]).
    ext_n = 9
    ext_arcs = [
        (0, 4), (4, 5), (5, 0),          # SCC cycle on {0,4,5} (w=0)
        (4, 6), (6, 2),                  # subdivision of (0,2): weights 3, 2
        (5, 7), (7, 8), (8, 3),          # subdivision of (0,3): weights 2, 5, 3
        (1, 3),                          # original (1,3): weight 2
    ]
    ext_w = [0, 0, 0, 3, 2, 2, 5, 3, 2]
    # Lift base_pack by assigning multiplicity 0 on SCC arcs and copying multiplicity onto every arc of each subdivided path:
    ext_pack = [
        [0, 0, 0, 1, 1, 1, 1, 1, 1],
        [0, 0, 0, 1, 1, 1, 1, 1, 1],
    ]
    tau_ext = verify_packing(ext_n, ext_arcs, ext_w, ext_pack)
    assert tau_ext == tau_base == 2

    # Also test nonuniform weights on Ferrers k=2 with 6 vertices (S1={0,1}, S2={2}, T1={3}, T2={4,5})
    # Arcs: (0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,4),(2,5)
    # Set weights w = [1, 1, 0, 1, 0, 1, 1, 1] -> wait:
    # delta^+(0)=2, delta^+(1)=2, delta^+(2)=2, delta^-(3)=2, delta^-(4)=2, delta^-(5)=2,
    # delta^+({0,1,3}) = {(0,4),(0,5),(1,4),(1,5)} has weight 1+0+0+1 = 2!
    # All dicuts have weight >= 2; tau = 2!
    f6_arcs = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)]
    f6_w = [1, 1, 0, 1, 0, 1, 1, 1]
    # J1 = [1, 0, 0, 0, 0, 1, 1, 0] -> hits 0:(0,3), 1:(1,5), 2:(2,4), 3:(0,3), 4:(2,4), 5:(1,5), {0,1,3}:(1,5)!
    # J2 = [0, 1, 0, 1, 0, 0, 0, 1] -> hits 0:(0,4), 1:(1,3), 2:(2,5), 3:(1,3), 4:(0,4), 5:(2,5), {0,1,3}:(0,4)!
    f6_pack = [
        [1, 0, 0, 0, 0, 1, 1, 0],
        [0, 1, 0, 1, 0, 0, 0, 1],
    ]
    tau_f6 = verify_packing(6, f6_arcs, f6_w, f6_pack)
    assert tau_f6 == 2
    print("[PASS] Check 2 (Theorem 2): SCC-blowup + series-subdivision lifting "
          "and non-trivial 0/1-weighted Ferrers packing verified (tau=nu=2).")


def gen_random_cograph(n, rng):
    """Generate a random connected cograph on n >= 2 vertices via a cotree."""
    def build(verts, force_join=False):
        if len(verts) == 1:
            return []
        k = rng.randint(1, len(verts) - 1)
        left, right = verts[:k], verts[k:]
        op = "join" if force_join else rng.choice(["join", "union"])
        edges = build(left, False) + build(right, False)
        if op == "join":
            for u in left:
                for v in right:
                    edges.append((u, v))
        return edges
    return build(list(range(n)), force_join=True)


def tarjan_scc(n, arcs):
    """Compute SCCs and condensation DAG."""
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    index = [0]
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack = []
    sccs = []

    def strongconnect(v):
        indices[v] = lowlink[v] = index[0]
        index[0] += 1
        stack.append(v)
        on_stack[v] = True
        for w in adj[v]:
            if indices[w] == -1:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif on_stack[w]:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(n):
        if indices[v] == -1:
            strongconnect(v)
    comp_id = [0] * n
    for cid, comp in enumerate(sccs):
        for v in comp:
            comp_id[v] = cid
    c_n = len(sccs)
    c_arcs = set()
    for u, v in arcs:
        cu, cv = comp_id[u], comp_id[v]
        if cu != cv:
            c_arcs.add((cu, cv))
    return c_n, list(c_arcs)


def check_theorem3():
    """Check 3: 100 random connected cographs with arbitrary orientations -> SSC condensation (dist <= 2)."""
    rng = random.Random(360360)
    cyclic_count = 0
    for trial in range(100):
        n = rng.choice([6, 7, 8])
        edges = gen_random_cograph(n, rng)
        arcs = [(u, v) if rng.random() < 0.5 else (v, u) for (u, v) in edges]
        c_n, c_arcs = tarjan_scc(n, arcs)
        if c_n < n:
            cyclic_count += 1
        if c_n == 1:
            continue
        in_deg = [0] * c_n
        out_deg = [0] * c_n
        adj = [[] for _ in range(c_n)]
        for u, v in c_arcs:
            out_deg[u] += 1
            in_deg[v] += 1
            adj[u].append(v)
        sources = [i for i in range(c_n) if in_deg[i] == 0]
        sinks = [i for i in range(c_n) if out_deg[i] == 0]
        # Verify every source reaches every sink in <= 2 steps
        for s in sources:
            dist = {s: 0}
            queue = [s]
            for x in queue:
                if dist[x] == 2:
                    continue
                for nb in adj[x]:
                    if nb not in dist:
                        dist[nb] = dist[x] + 1
                        queue.append(nb)
            for t in sinks:
                assert t in dist and dist[t] <= 2, f"Trial {trial}: s={s} failed to reach t={t} in <=2 steps"
    print(f"[PASS] Check 3 (Theorem 3): 100/100 random connected cograph digraphs "
          f"({cyclic_count} with directed cycles) have SSC condensation with source-to-sink dist <= 2.")


def check_theorem4a():
    """Check 4: Exact non-TU obstruction (det = 2) on the 8-vertex, 12-arc bipartite 3-cube Q3."""
    arcs_q3 = []
    for u in [0, 3, 5, 6]:
        for bit in [1, 2, 4]:
            arcs_q3.append((u, u ^ bit))
    dicuts = get_dicuts(8, arcs_q3)
    mins = minimal_dicuts(dicuts)
    assert len(arcs_q3) == 12
    assert len(mins) == 12
    # Locate the 3 arcs entering sink 1: (0,1), (3,1), (5,1)
    c0 = arcs_q3.index((0, 1))
    c1 = arcs_q3.index((3, 1))
    c2 = arcs_q3.index((5, 1))
    # Locate the 3 non-star minimal dicuts of size 6 that each contain exactly 2 of {c0, c1, c2}
    tri_rows = [c for c in mins if len(c) == 6 and sum(1 for a in (c0, c1, c2) if a in c) == 2]
    assert len(tri_rows) == 3
    sub = [[1 if a in r else 0 for a in (c0, c1, c2)] for r in tri_rows]
    det = exact_det_int(sub)
    assert abs(det) == 2, f"Expected |det|=2 on Q3, got {det}"
    print(f"[PASS] Check 4 (Theorem 4a): 3-cube Q3 (8v, 12a, 12 minimal dicuts) "
          f"has explicit 3x3 minimal-dicut submatrix with exact |det| = {abs(det)} (non-TU).")


def check_theorem4b():
    """Check 5: Exact fractional extreme point of P(D_prism, w, 2) on 6-vertex SSC triangular prism."""
    arcs = [(0, 1), (2, 1), (0, 2), (3, 4), (4, 5), (3, 5), (3, 0), (4, 1), (5, 2)]
    w = [0, 1, 1, 1, 0, 1, 1, 1, 1]
    n = 6
    m = len(arcs)
    # 1. Verify SSC: unique source 3, unique sink 1, acyclic
    c_n, c_arcs = tarjan_scc(n, arcs)
    assert c_n == 6
    in_deg = [0] * n
    out_deg = [0] * n
    for u, v in arcs:
        out_deg[u] += 1
        in_deg[v] += 1
    sources = [i for i in range(n) if in_deg[i] == 0]
    sinks = [i for i in range(n) if out_deg[i] == 0]
    assert sources == [3] and sinks == [1]

    # 2. Verify tau = 2 and explicit integral 2-dijoin packing (nu = 2)
    # Arcs: 0:(0,1)[0], 1:(2,1)[1], 2:(0,2)[1], 3:(3,4)[1], 4:(4,5)[0],
    #       5:(3,5)[1], 6:(3,0)[1], 7:(4,1)[1], 8:(5,2)[1]
    # J1 = [0, 1, 0, 1, 0, 0, 1, 0, 1] -> (2,1),(3,4),(3,0),(5,2)
    # J2 = [0, 0, 1, 0, 0, 1, 0, 1, 0] -> (0,2),(3,5),(4,1)
    pack = [
        [0, 1, 1, 0, 0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0, 1, 0, 1, 1],
    ]
    tau = verify_packing(n, arcs, w, pack)
    assert tau == 2

    # 3. Verify x* = (0, 1/2, 1, 0, 0, 1/2, 1/2, 1/2, 0) is a FRACTIONAL EXTREME POINT of P(D_prism, w, 2)
    h = Fraction(1, 2)
    x_star = [Fraction(0), h, Fraction(1), Fraction(0), Fraction(0), h, h, h, Fraction(0)]
    dicuts = get_dicuts(n, arcs)
    active_rows = []
    # Box constraints 0 <= x_i <= w_i
    for i in range(m):
        assert Fraction(0) <= x_star[i] <= Fraction(w[i])
        if x_star[i] == 0 or x_star[i] == w[i]:
            row = [Fraction(0)] * m
            row[i] = Fraction(1)
            active_rows.append(row)
    # Dicut peeling constraints: 1 <= x(C) <= w(C) - 1
    for c in dicuts:
        val = sum(x_star[i] for i in c)
        cw = sum(w[i] for i in c)
        assert Fraction(1) <= val <= Fraction(cw - 1), f"x* violated dicut {c}: {val} not in [1, {cw-1}]"
        if val == 1 or val == cw - 1:
            row = [Fraction(1) if i in c else Fraction(0) for i in range(m)]
            active_rows.append(row)

    rk = exact_rank_fraction(active_rows)
    assert rk == m, f"Expected active constraint rank {m}, got {rk}"
    print(f"[PASS] Check 5 (Theorem 4b): 6-vertex SSC triangular prism has tau=nu=2 "
          f"yet P(D_prism, w, 2) has exact fractional extreme point x* with active-constraint rank {rk}/{m}.")


def check_disconnected_nonempty_cuts():
    """Disconnected polytree-reachability graph: two single-arc components."""
    n, arcs, allowed = build_polytree_digraph(
        5, [(0,1),(2,1),(2,3),(4,3)], [1,0,0,0,1], [0,1,0,1,0])
    assert len(arcs) == 2 and n == 4
    cuts = get_dicuts(n, arcs)
    assert set(cuts) == {frozenset({0}),frozenset({1}),frozenset({0,1})}
    mins = minimal_dicuts(cuts)
    assert set(mins) == {frozenset({0}),frozenset({1})}
    assert all(c in allowed for c in mins)
    print("[PASS] Disconnected regression: empty cuts excluded; minimal cuts lie in one component.")


if __name__ == "__main__":
    check_theorem1()
    check_theorem2()
    check_theorem3()
    check_theorem4a()
    check_theorem4b()
    check_disconnected_nonempty_cuts()
    print("ALL 5 ORIGINAL VERIFICATION CHECKS PASSED (exact integer/rational cut, determinant and rank checks).")

