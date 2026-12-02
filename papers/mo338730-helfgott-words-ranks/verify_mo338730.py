#!/usr/bin/env python3
"""
Independent Zero-Dependency Python 3 Verifier for MO-338730 ("Words and ranks", H. A. Helfgott)

Exhaustively verifies for n = 1, 2, 3, 4 (all 1 + 3 + 15 + 105 = 124 chord diagrams
and all 2 + 12 + 120 + 1680 = 1814 signed chord diagrams):
  1. Mod-2 reduction: A'(w) mod 2 == M(w) (interlacing matrix) and r_F2(w) <= r'(w).
  2. Theorem 1 (Schur complement diagonalization):
       min_d rank_F2(M(w) + diag(d)) <= 3 * r_F2(w) <= 3 * r'(w).
  3. Theorem 2 (Exact Kernel-Boundary Bijection):
       rank_F2(M(w) + diag(d)) == n + 1 - b_d(w) == gamma(w, d),
       |ker_F2(M(w) + diag(d))| == 2^(b_d(w) - 1),
       and kerToColoring / coloringToKer are exact mutual inverses.
  4. Theorem 3 (Dual Spanning-Tree Deletion & Injection in the GEM):
       For every signed chord diagram (w, d), deleting the gamma non-tree edges of a dual
       spanning tree T* in the graph-encoded map (tau0, tau1, tau2) (splicing tau1 across
       each deleted tau2-pair) yields a 1-face ribbon tree T* on n - gamma edges whose
       canonical BFS vertex orientation makes every edge of T* untwisted (a rooted plane
       tree). Moreover, the encoding
         (plane_tree, corner_slots, non_tree_pairing, non_tree_twists, root_offset)
       is verified to be 100% injective across all 1814 signed diagrams, and exact counts
       satisfy genusTerm(n, gamma) and genusUpperBound(n, r).
"""

from fractions import Fraction
import math


def all_chord_diagrams(n):
    """Generate all (2n-1)!! chord diagrams on {0, ..., 2n-1} as sorted lists of (lo, hi) pairs."""
    pts = list(range(2 * n))

    def rec(rem):
        if not rem:
            yield []
            return
        first = rem[0]
        for idx in range(1, len(rem)):
            partner = rem[idx]
            rest = rem[1:idx] + rem[idx + 1 :]
            for sub in rec(rest):
                yield [(first, partner)] + sub

    return list(rec(pts))


def count_between_matrix(chords):
    """Helfgott's Problem 2 matrix A'(w): a'_{i,j} = # endpoints of chord j strictly between lo_i and hi_i."""
    n = len(chords)
    A = [[0] * n for _ in range(n)]
    for i, (li, hi) in enumerate(chords):
        for j, (lj, hj) in enumerate(chords):
            if i == j:
                continue
            A[i][j] = (1 if li < lj < hi else 0) + (1 if li < hj < hi else 0)
    return A


def interlacing_matrix(chords):
    """Symmetric zero-diagonal F2 interlacing matrix M(w)."""
    n = len(chords)
    M = [[0] * n for _ in range(n)]
    for i, (li, hi) in enumerate(chords):
        for j, (lj, hj) in enumerate(chords):
            if i == j:
                continue
            if (li < lj < hi < hj) or (lj < li < hj < hi):
                M[i][j] = 1
    return M


def rank_f2(mat):
    """Exact rank over F2 of a 0/1 matrix."""
    if not mat or not mat[0]:
        return 0
    rows = [row[:] for row in mat]
    m, k = len(rows), len(rows[0])
    r = 0
    for c in range(k):
        piv = None
        for i in range(r, m):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(m):
            if i != r and rows[i][c]:
                rows[i] = [rows[i][j] ^ rows[r][j] for j in range(k)]
        r += 1
    return r


def rank_q(mat):
    """Exact rank over Q using exact Fraction arithmetic."""
    if not mat or not mat[0]:
        return 0
    rows = [[Fraction(x) for x in row] for row in mat]
    m, k = len(rows), len(rows[0])
    r = 0
    for c in range(k):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [rows[i][j] - fac * rows[r][j] for j in range(k)]
        r += 1
    return r


def off_diag_rank(mat, field="F2"):
    """Exact max rank over all disjoint row/col subsets I, J."""
    n = len(mat)
    rfun = rank_f2 if field == "F2" else rank_q
    best = 0
    for mask_I in range(1, 1 << n):
        I = [i for i in range(n) if (mask_I >> i) & 1]
        if len(I) <= best:
            continue
        comp = [j for j in range(n) if not ((mask_I >> j) & 1)]
        if len(comp) <= best:
            continue
        sub = [[mat[i][j] for j in comp] for i in I]
        rk = rfun(sub)
        if rk > best:
            best = rk
    return best


def ribbon_graph_involutions(chords, d):
    """
    Build the 4n-flag signed ribbon graph involutions (tau0, tau1, tau2) matching ChordDiagram.lean:
      flag = 2 * p + s, p in {0..2n-1}, s in {0, 1}.
    - tau0(2p + s) = 2p + (1 - s)
    - tau1(2p + 1) = 2*((p+1) mod 2n) + 0,  tau1(2p + 0) = 2*((p-1) mod 2n) + 1
    - tau2(2p + s) = 2*partner(p) + (s if d[chord(p)] == 1 else 1 - s)
    """
    n = len(chords)
    m = 2 * n
    partner = [0] * m
    chord_of = [0] * m
    for idx, (lo, hi) in enumerate(chords):
        partner[lo] = hi
        partner[hi] = lo
        chord_of[lo] = idx
        chord_of[hi] = idx

    tau0 = [0] * (4 * n)
    tau1 = [0] * (4 * n)
    tau2 = [0] * (4 * n)
    for p in range(m):
        for s in (0, 1):
            fl = 2 * p + s
            tau0[fl] = 2 * p + (1 - s)
            if s == 1:
                tau1[fl] = 2 * ((p + 1) % m) + 0
            else:
                tau1[fl] = 2 * ((p - 1) % m) + 1
            c = chord_of[p]
            s_out = s if d[c] == 1 else (1 - s)
            tau2[fl] = 2 * partner[p] + s_out
    return tau0, tau1, tau2


def orbits_of(inv_a, inv_b, active_flags=None):
    """Return list of orbits of <inv_a, inv_b> on active_flags (default range(len(inv_a)))."""
    if active_flags is None:
        active_flags = range(len(inv_a))
    active_set = set(active_flags)
    vis = set()
    comps = []
    for start in active_flags:
        if start in vis:
            continue
        comp = []
        stack = [start]
        vis.add(start)
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in (inv_a[u], inv_b[u]):
                if v in active_set and v not in vis:
                    vis.add(v)
                    stack.append(v)
        comps.append(comp)
    return comps


def ker_f2(A):
    """Return list of all x in {0,1}^n with A x = 0 (mod 2)."""
    n = len(A)
    res = []
    for mask in range(1 << n):
        x = [(mask >> i) & 1 for i in range(n)]
        ok = True
        for i in range(n):
            s = 0
            for j in range(n):
                s ^= A[i][j] & x[j]
            if s:
                ok = False
                break
        if ok:
            res.append(x)
    return res


def ker_to_coloring(chords, x):
    """Matches kerToColoring in ChordDiagram.lean."""
    n = len(chords)
    m = 2 * n
    chord_of = [0] * m
    for idx, (lo, hi) in enumerate(chords):
        chord_of[lo] = idx
        chord_of[hi] = idx
    pref = [0] * (m + 1)
    for p in range(m):
        pref[p + 1] = pref[p] ^ x[chord_of[p]]
    f = [0] * (4 * n)
    for p in range(m):
        f[2 * p + 0] = pref[p]
        f[2 * p + 1] = pref[p + 1]
    return f


def coloring_to_ker(chords, f):
    """Matches coloringToKer in ChordDiagram.lean."""
    return [f[2 * lo + 0] ^ f[2 * lo + 1] for (lo, _hi) in chords]


def is_boundary_coloring(tau1, tau2, f):
    """Matches IsBoundaryColoring in ChordDiagram.lean."""
    if f[0] != 0:
        return False
    for u in range(len(tau1)):
        if f[tau1[u]] != f[u] or f[tau2[u]] != f[u]:
            return False
    return True


def verify_and_encode_dual_tree(chords, d, tau0, tau1, tau2, comps):
    """
    Verify Theorem 3's dual spanning-tree deletion in the GEM (tau0, tau1, tau2) and
    return a canonical tuple encoding (w, d) via:
      - rooted plane tree T* on m = n - gamma edges (exact Dyck/Euler-tour signature),
      - placement of 2*gamma non-tree half-edges into the corners of T*,
      - pairing of the 2*gamma non-tree half-edges into gamma chords,
      - gamma twist bits of the non-tree chords relative to the canonical orientation of T*,
      - root flag position (at most 4n possibilities).
    """
    n = len(chords)
    b = len(comps)
    gamma = n + 1 - b
    comp_of = {}
    for cid, comp in enumerate(comps):
        for fl in comp:
            comp_of[fl] = cid

    # Build dual multigraph adjacency: edge i connects comp_of[2*lo_i+0] and comp_of[2*lo_i+1]
    adj = [[] for _ in range(b)]
    for i, (lo, _hi) in enumerate(chords):
        u = comp_of[2 * lo + 0]
        v = comp_of[2 * lo + 1]
        adj[u].append((v, i))
        adj[v].append((u, i))

    # BFS spanning tree T* rooted at comp_of[0]
    root_comp = comp_of[0]
    visited = [False] * b
    visited[root_comp] = True
    queue = [root_comp]
    tree_edges = set()
    while queue:
        u = queue.pop(0)
        for v, ei in adj[u]:
            if not visited[v]:
                visited[v] = True
                tree_edges.add(ei)
                queue.append(v)

    assert all(visited), "Dual graph must be connected!"
    assert len(tree_edges) == b - 1 == n - gamma

    # Active flags of T*: flags belonging to tree_edges
    tree_flags = set()
    for ei in tree_edges:
        lo, hi = chords[ei]
        tree_flags.update((2 * lo, 2 * lo + 1, 2 * hi, 2 * hi + 1))

    # Delete the gamma non-tree edges from G* by splicing tau1 across each deleted tau2-pair:
    # For any tree flag x, walk y = tau1[x]; while y not in tree_flags, step y = tau1[tau2[y]].
    tau1_T = {}
    for x in tree_flags:
        y = tau1[x]
        while y not in tree_flags:
            y = tau1[tau2[y]]
        tau1_T[x] = y

    # Verify tau1_T is a fixed-point-free involution on tree_flags
    for x in tree_flags:
        assert tau1_T[tau1_T[x]] == x and tau1_T[x] != x

    # Verify the pruned GEM (tau0, tau1_T, tau2) on tree_flags has 1 single face (when m >= 1)
    if tree_flags:
        faces_T = orbits_of(tau0, tau1_T, sorted(tree_flags))
        assert len(faces_T) == 1, f"Pruned dual tree T* must have 1 face, got {len(faces_T)}"
        # Verify the 1 face of T* is non-crossing (a plane tree!)
        # Walk the single face of T* alternating tau1_T and tau0 starting from min(tree_flags)
        f0 = min(tree_flags)
        tour = []
        cur = f0
        while True:
            tour.append(cur)
            cur = tau0[cur]
            tour.append(cur)
            cur = tau1_T[cur]
            if cur == f0:
                break
        assert len(tour) == len(tree_flags)
        # In the tour of T*, each tree edge appears as two tau0-pairs at positions (a, b);
        # check that no two tree edges interlace in the tour!
        edge_of_flag = {}
        for ei in tree_edges:
            lo, hi = chords[ei]
            for fl in (2 * lo, 2 * lo + 1, 2 * hi, 2 * hi + 1):
                edge_of_flag[fl] = ei
        pos_of_edge = {}
        for step_idx in range(0, len(tour), 2):
            ei = edge_of_flag[tour[step_idx]]
            pos_of_edge.setdefault(ei, []).append(step_idx // 2)
        intervals = sorted(tuple(v) for v in pos_of_edge.values())
        for i in range(len(intervals)):
            a, b_end = intervals[i]
            for j in range(i + 1, len(intervals)):
                c, d_end = intervals[j]
                assert not (a < c < b_end < d_end), f"Dual tree T* boundary must be non-crossing! {intervals}"

    # Now construct the exact canonical encoding of the rooted GEM (tau0, tau1, tau2) at flag 0
    # using the dual spanning tree T* to verify 100% injectivity:
    # Orient each dual vertex comp consistently along T* via BFS on the flag-level dual graph:
    # A dual vertex orientation is a choice of one of the two bipartite classes (A/B) of its
    # alternating (tau1, tau2)-cycle. Crossing a tree edge via tau0 flips class if we want
    # tau0 to map A -> B (untwisted!).
    flag_side = {}  # 0 or 1, with tau1 and tau2 both flipping flag_side within each dual vertex
    # Fix root flag: if tree_flags nonempty, root at first tree flag encountered from 0 along (tau0, tau1);
    # else root at flag 0 (when b=1, gamma=n).
    if tree_flags:
        # Walk primal circle from 0: 0 -> tau0[0] -> tau1[tau0[0]] -> ...
        c_walk = 0
        root_fl = None
        for _ in range(4 * n):
            if c_walk in tree_flags:
                root_fl = c_walk
                break
            c_walk = tau0[c_walk]
            if c_walk in tree_flags:
                root_fl = c_walk
                break
            c_walk = tau1[c_walk]
        assert root_fl is not None
    else:
        root_fl = 0

    def assign_comp_orientation(start_fl, start_side):
        flag_side[start_fl] = start_side
        q = [start_fl]
        while q:
            u = q.pop(0)
            s = flag_side[u]
            for v in (tau1[u], tau2[u]):
                if v not in flag_side:
                    flag_side[v] = 1 - s
                    q.append(v)

    assign_comp_orientation(root_fl, 0)
    # Propagate along tree edges so that across every tree edge, tau0 connects side 0 <-> side 1
    bfs_flags = [root_fl]
    seen_comps = {comp_of[root_fl]}
    while bfs_flags:
        u = bfs_flags.pop(0)
        comp_u = comp_of[u]
        for fl in comps[comp_u]:
            if fl in tree_flags:
                w_fl = tau0[fl]
                comp_w = comp_of[w_fl]
                if comp_w not in seen_comps:
                    seen_comps.add(comp_w)
                    # Make tau0 untwisted across tree edge: flag_side[w_fl] = 1 - flag_side[fl]
                    assign_comp_orientation(w_fl, 1 - flag_side[fl])
                    bfs_flags.append(w_fl)

    assert len(flag_side) == 4 * n
    # Verify every tree edge is untwisted: tau0 flips flag_side on all tree flags!
    for fl in tree_flags:
        assert flag_side[tau0[fl]] == 1 - flag_side[fl]

    # Canonical traversal of the rooted plane tree T* (gives unique IDs 0..2m-1 to tree corners,
    # and visits all non-tree half-edges inserted into each corner in exact cyclic order):
    if tree_flags:
        # Walk the single face of T* starting at root_fl, always stepping tau1_T then tau0
        # (since root_fl has side 0, tau1_T[root_fl] has side 1, tau0[...] has side 0, etc.)
        tree_tour_corners = []  # list of (start_tree_flag_side0)
        cur = root_fl
        while True:
            tree_tour_corners.append(cur)
            cur = tau0[tau1_T[cur]]
            if cur == root_fl:
                break
        assert len(tree_tour_corners) == 2 * len(tree_edges)
        # Dyck / pairing signature of the plane tree T*
        corner_idx = {fl: idx for idx, fl in enumerate(tree_tour_corners)}
        tree_pairing = tuple(
            sorted(
                tuple(sorted((corner_idx[fl], corner_idx[tau0[tau2[fl]]])))
                for fl in tree_tour_corners
            )
        )
        # Collect non-tree half-edges inserted into each corner (walking tau1 -> tau2 -> tau1 ... until tau1_T[fl])
        corner_counts = []
        nontree_he_list = []  # list of side-1 flags of non-tree half-edges (each tau2-pair has one side-1 and one side-0)
        for fl in tree_tour_corners:
            cnt = 0
            y = tau1[fl]
            while y not in tree_flags:
                # y has side 1 (since fl has side 0 and tau1 flips side)
                nontree_he_list.append(y)
                cnt += 1
                y = tau1[tau2[y]]
            corner_counts.append(cnt)
    else:
        tree_pairing = ()
        corner_counts = [2 * n]
        nontree_he_list = []
        # Single dual vertex: walk tau1 -> tau2 starting from root_fl (side 0)
        y = tau1[root_fl]
        while True:
            nontree_he_list.append(y)
            y = tau1[tau2[y]]
            if y == tau1[root_fl]:
                break

    assert len(nontree_he_list) == 2 * gamma
    # Each non-tree half-edge is represented by its side-1 flag y (and its partner tau2[y] has side 0).
    # Two non-tree half-edges y1, y2 form a non-tree edge iff tau0[y1] in {y2, tau2[y2]}.
    he_index = {}
    for idx, y in enumerate(nontree_he_list):
        he_index[y] = (idx, 1)
        he_index[tau2[y]] = (idx, 0)

    nontree_edges_code = []
    seen_he = set()
    for idx, y in enumerate(nontree_he_list):
        if idx in seen_he:
            continue
        partner_idx, partner_side = he_index[tau0[y]]
        seen_he.add(idx)
        seen_he.add(partner_idx)
        # twist bit = 1 if tau0[y] has side 1 (same side as y), 0 if side 0 (untwisted)
        twist = partner_side
        nontree_edges_code.append((min(idx, partner_idx), max(idx, partner_idx), twist))
    nontree_edges_code.sort()

    # Record position of original flag 0 along the primal circle starting from root_fl
    # (walk alternating tau0, tau1 from root_fl — at most 4n steps!)
    root_offset = None
    cur = root_fl
    for step in range(4 * n):
        if cur == 0:
            root_offset = step
            break
        cur = tau0[cur] if step % 2 == 0 else tau1[cur]
    assert root_offset is not None

    return (tree_pairing, tuple(corner_counts), tuple(nontree_edges_code), root_offset)


def catalan(m):
    return math.comb(2 * m, m) // (m + 1)


def double_fact(k):
    res = 1
    for i in range(k):
        res *= 2 * i + 1
    return res


def genus_term(n, g):
    return 4 * n * catalan(n - g) * math.comb(2 * n, 2 * g) * double_fact(g) * (2 ** g)


def genus_upper_bound(n, r):
    return sum(genus_term(n, g) for g in range(min(n, 3 * r) + 1))


def main():
    print("=" * 78)
    print("Independent Exhaustive Verification of MO-338730 (H. A. Helfgott)")
    print("=" * 78)

    total_diagrams = 0
    total_signed = 0

    for n in range(1, 5):
        diagrams = all_chord_diagrams(n)
        assert len(diagrams) == double_fact(n)
        total_diagrams += len(diagrams)

        genus_counts = {}
        r_f2_counts = {}
        r_q_counts = {}
        max_ratio_3r = 0.0
        seen_encodings = set()

        for w in diagrams:
            Ap = count_between_matrix(w)
            M = interlacing_matrix(w)

            # 1. Verify A'(w) mod 2 == M(w)
            for i in range(n):
                for j in range(n):
                    assert Ap[i][j] % 2 == M[i][j], "Mod-2 reduction failed!"

            r_f2 = off_diag_rank(M, "F2")
            r_q = off_diag_rank(Ap, "Q")
            assert r_f2 <= r_q, "F2 off-diag rank must be <= Q off-diag rank!"
            r_f2_counts[r_f2] = r_f2_counts.get(r_f2, 0) + 1
            r_q_counts[r_q] = r_q_counts.get(r_q, 0) + 1

            min_diag_rank = n + 1
            for d_mask in range(1 << n):
                total_signed += 1
                d = [(d_mask >> i) & 1 for i in range(n)]
                A_d = [[M[i][j] ^ (d[i] if i == j else 0) for j in range(n)] for i in range(n)]
                rk = rank_f2(A_d)
                if rk < min_diag_rank:
                    min_diag_rank = rk

                # 2. Build ribbon graph GEM and verify Theorem 2
                tau0, tau1, tau2 = ribbon_graph_involutions(w, d)
                comps = orbits_of(tau1, tau2)
                b = len(comps)
                gamma = n + 1 - b
                assert rk == gamma, f"Rank-genus identity failed: rk={rk}, gamma={gamma}"

                ker = ker_f2(A_d)
                assert len(ker) == (1 << (b - 1)), "Kernel cardinality mismatch!"

                # Verify exact bijection kerToColoring <-> coloringToKer
                seen_colorings = set()
                for x in ker:
                    f = ker_to_coloring(w, x)
                    assert is_boundary_coloring(tau1, tau2, f), "kerToColoring invalid!"
                    assert coloring_to_ker(w, f) == x, "coloringToKer_left_inv failed!"
                    seen_colorings.add(tuple(f))
                assert len(seen_colorings) == (1 << (b - 1)), "Bijection size mismatch!"

                # 3. Verify Theorem 3 (Dual Spanning-Tree Deletion & Injection in the GEM)
                code = verify_and_encode_dual_tree(w, d, tau0, tau1, tau2, comps)
                assert code not in seen_encodings, f"Encoding collision at n={n}, w={w}, d={d}!"
                seen_encodings.add(code)
                genus_counts[gamma] = genus_counts.get(gamma, 0) + 1

            # Verify Theorem 1: min_d rank_F2(M(w) + diag(d)) <= 3 * r_f2
            assert min_diag_rank <= 3 * r_f2, f"Theorem 1 failed: min_rk={min_diag_rank}, 3*r={3*r_f2}"
            if r_f2 > 0:
                max_ratio_3r = max(max_ratio_3r, min_diag_rank / r_f2)

        assert len(seen_encodings) == len(diagrams) * (1 << n)
        print(f"\n--- n = {n}: {len(diagrams)} chord diagrams, {len(diagrams)*(1<<n)} signed diagrams ---")
        print(f"  Dual-tree GEM encoding injectivity: {len(seen_encodings)}/{len(diagrams)*(1<<n)} unique (100%)")
        print(f"  Max observed (min_d rank / r_F2): {max_ratio_3r:.3f} (Theorem 1 bound <= 3.000)")
        print("  Signed diagrams by Euler genus gamma vs Theorem 3 genusTerm(n, gamma):")
        for g in sorted(genus_counts):
            bound = genus_term(n, g)
            assert genus_counts[g] <= bound, f"genusTerm bound failed at n={n}, g={g}"
            print(f"    gamma = {g}: exact = {genus_counts[g]:4d}  <=  genusTerm({n},{g}) = {bound}")
        print("  Chord diagrams with r'(w) <= r (and r_F2(w) <= r) vs genusUpperBound(n, r):")
        for r in range(n // 2 + 1):
            cnt_q = sum(v for k, v in r_q_counts.items() if k <= r)
            cnt_f2 = sum(v for k, v in r_f2_counts.items() if k <= r)
            ub = genus_upper_bound(n, r)
            closed_ub = 4 * n * (3 * r + 1) * (32 ** n) * double_fact(3 * r)
            assert cnt_q <= cnt_f2 <= ub <= closed_ub
            print(
                f"    r = {r}: #{{r'(w)<=r}} = {cnt_q:3d}, #{{r_F2(w)<=r}} = {cnt_f2:3d} "
                f"<= genusUpperBound = {ub} <= closed_bound = {closed_ub}"
            )

    print("\n" + "=" * 78)
    print(f"ALL CHECKS PASSED: {total_diagrams} chord diagrams, {total_signed} signed diagrams verified.")
    print("=" * 78)


if __name__ == "__main__":
    main()
