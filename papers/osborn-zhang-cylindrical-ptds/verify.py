#!/usr/bin/env python3
"""
Independent Zero-Dependency Python 3 Verifier for:
  Complete Resolution of Osborn & Zhang (JCMCC 129, 2026), Problem 2.8:
  Proper Total Dominating Sets in Cylindrical Graphs C_n □ P_m.

Verifies:
  1. Direct & pumped PTDS constructions for ALL odd n in [5, 25] and m in [3, 25]
     with m != 4 and (n, m) not in {(5, 6), (5, 8)}.
  2. Exact column-transition digraph & Tarjan SCC bipartiteness proof that
     C_n □ P_4 has NO PTDS for EVERY odd n >= 3 (972 valid triples, 2,156 edges,
     2 nontrivial SCCs of sizes 586 and 10, max condensation-DAG rank 6).
  3. Exact transfer-matrix DP & meet-in-the-middle proof that C_5 □ P_6 and
     C_5 □ P_8 have NO PTDS (|Reach_2|=60, |Reach_3|=160, |Reach_4|=350, |Reach_5|=480).
"""

import sys
from collections import deque

# --- 1. Direct PTDS definition on C_n □ P_m ---

def check_ptds_grid(n, m, grid):
    """Verify from first principles that `grid` (m x n booleans) is a PTDS of C_n □ P_m."""
    assert len(grid) == m and all(len(row) == n for row in grid)
    sig = [[0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            cnt = int(grid[i][(j - 1) % n]) + int(grid[i][(j + 1) % n])
            if i > 0:
                cnt += int(grid[i - 1][j])
            if i + 1 < m:
                cnt += int(grid[i + 1][j])
            if cnt < 1:
                return False
            sig[i][j] = cnt
    for i in range(m):
        for j in range(n):
            if sig[i][j] == sig[i][(j + 1) % n]:
                return False
            if i + 1 < m and sig[i][j] == sig[i + 1][j]:
                return False
    return True


def masks_to_grid(n, rows):
    return [[bool((r >> (n - 1 - j)) & 1) for j in range(n)] for r in rows]


def expand_r9_to_grid(n, rows7):
    """Expand 7-bit row codes (5-col defect + 2-col periodic tail) to odd width n >= 9."""
    assert n >= 9 and n % 2 == 1
    grid = []
    for r7 in rows7:
        row = []
        for j in range(n):
            if j < 5:
                row.append(bool((r7 >> (6 - j)) & 1))
            elif j % 2 == 1:
                row.append(bool((r7 >> 1) & 1))
            else:
                row.append(bool(r7 & 1))
        grid.append(row)
    return grid


# --- 2. Verified Construction Templates (identical to CylindricalPTDS/Constructions.lean) ---

C5_DIRECT = {
    3:  [11, 29, 11],
    5:  [11, 14, 10, 18, 29],
    10: [11, 29, 15, 22, 28, 10, 23, 27, 9, 23],
}
C5_A, C5_B = 15, 5
C5_TOP = [28, 13, 5, 15, 5]
C5_BOT_ODD  = [9, 30]
C5_BOT_EVEN = [13, 28, 9, 23, 15, 10, 23]

C7_DIRECT = {
    3:  [43, 125, 43],
    5:  [15, 114, 7, 85, 51],
    6:  [27, 45, 124, 15, 118, 109],
    7:  [15, 114, 6, 86, 85, 60, 117],
    8:  [15, 114, 7, 85, 59, 112, 55, 110],
    10: [15, 114, 7, 85, 19, 84, 101, 71, 93, 59],
}
C7_A, C7_B = 21, 63
C7_TOP = [23, 51, 21, 63, 21, 63]
C7_BOT_ODD  = [5, 41, 126]
C7_BOT_EVEN = [5, 45, 116, 60, 55, 91]

R9_DIRECT = {
    3: [45, 119, 45],
    6: [55, 90, 121, 127, 45, 91],
    8: [29, 95, 25, 74, 119, 114, 55, 110],
}
R9_A, R9_B = 105, 91
R9_TOP = [57, 91, 105, 91]
R9_BOT_ODD  = [57]
R9_BOT_EVEN = [25, 82, 79, 94, 53, 91]


def construct_ptds(n, m):
    assert n >= 5 and n % 2 == 1 and m >= 3 and m != 4
    assert (n, m) not in {(5, 6), (5, 8)}
    if n == 5:
        if m in C5_DIRECT:
            rows = C5_DIRECT[m]
        elif m % 2 == 1:
            q = (m - 7) // 2
            rows = C5_TOP + [C5_A, C5_B] * q + C5_BOT_ODD
        else:
            q = (m - 12) // 2
            rows = C5_TOP + [C5_A, C5_B] * q + C5_BOT_EVEN
        return masks_to_grid(5, rows)
    elif n == 7:
        if m in C7_DIRECT:
            rows = C7_DIRECT[m]
        elif m % 2 == 1:
            q = (m - 9) // 2
            rows = C7_TOP + [C7_A, C7_B] * q + C7_BOT_ODD
        else:
            q = (m - 12) // 2
            rows = C7_TOP + [C7_A, C7_B] * q + C7_BOT_EVEN
        return masks_to_grid(7, rows)
    else:
        if m in R9_DIRECT:
            rows7 = R9_DIRECT[m]
        elif m % 2 == 1:
            q = (m - 5) // 2
            rows7 = R9_TOP + [R9_A, R9_B] * q + R9_BOT_ODD
        else:
            q = (m - 10) // 2
            rows7 = R9_TOP + [R9_A, R9_B] * q + R9_BOT_EVEN
        return expand_r9_to_grid(n, rows7)


# --- 3. Universal P_4 Non-Existence Verification (SCC Bipartiteness) ---

def verify_p4_obstruction():
    def col_sig(c0, c1, c2):
        s = []
        for i in range(4):
            h = ((c0 >> i) & 1) + ((c2 >> i) & 1)
            u = ((c1 >> (i - 1)) & 1) if i > 0 else 0
            d = ((c1 >> (i + 1)) & 1) if i < 3 else 0
            s.append(h + u + d)
        return tuple(s)

    valid = {}
    for c0 in range(16):
        for c1 in range(16):
            for c2 in range(16):
                s = col_sig(c0, c1, c2)
                if all(x >= 1 for x in s) and all(s[i] != s[i + 1] for i in range(3)):
                    valid[(c0, c1, c2)] = s

    adj = {u: [] for u in valid}
    edges = 0
    for (c0, c1, c2), s1 in valid.items():
        for c3 in range(16):
            v = (c1, c2, c3)
            if v in valid and all(s1[i] != valid[v][i] for i in range(4)):
                adj[(c0, c1, c2)].append(v)
                edges += 1

    # Tarjan SCC (iterative)
    idx_counter = 0
    stack, on_stack, indices, lowlink, sccs = [], set(), {}, {}, []
    for root in valid:
        if root in indices:
            continue
        call = [(root, 0)]
        indices[root] = lowlink[root] = idx_counter
        idx_counter += 1
        stack.append(root)
        on_stack.add(root)
        while call:
            u, ni = call[-1]
            if ni < len(adj[u]):
                call[-1] = (u, ni + 1)
                w = adj[u][ni]
                if w not in indices:
                    indices[w] = lowlink[w] = idx_counter
                    idx_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    call.append((w, 0))
                elif w in on_stack:
                    lowlink[u] = min(lowlink[u], indices[w])
            else:
                call.pop()
                if call:
                    p = call[-1][0]
                    lowlink[p] = min(lowlink[p], lowlink[u])
                if lowlink[u] == indices[u]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(comp)

    scc_id = {u: i for i, comp in enumerate(sccs) for u in comp}
    comp_adj = [set() for _ in range(len(sccs))]
    for u in valid:
        for v in adj[u]:
            if scc_id[u] != scc_id[v]:
                comp_adj[scc_id[u]].add(scc_id[v])
    dag_rank = [0] * len(sccs)
    for i in range(len(sccs)):
        if comp_adj[i]:
            dag_rank[i] = 1 + max(dag_rank[j] for j in comp_adj[i])

    color = {}
    for comp in sccs:
        cset = set(comp)
        for st in comp:
            if st in color:
                continue
            color[st] = 0
            q = deque([st])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v in cset:
                        if v not in color:
                            color[v] = 1 - color[u]
                            q.append(v)
                        else:
                            assert color[v] == 1 - color[u], "Non-bipartite SCC found!"

    for u in valid:
        for v in adj[u]:
            ru, rv = dag_rank[scc_id[u]], dag_rank[scc_id[v]]
            assert rv <= ru
            if rv == ru:
                assert color[v] == 1 - color[u]

    nontriv = sorted([len(c) for c in sccs if len(c) > 1 or (len(c) == 1 and c[0] in adj[c[0]])], reverse=True)
    return len(valid), edges, len(sccs), nontriv, max(dag_rank)


# --- 4. Exact Transfer-Matrix DP for C_5 □ P_m (m = 4, 6, 8) ---

def verify_c5_exceptions():
    def row_sig5(prev_m, cur_m, next_m):
        s = []
        for j in range(5):
            jL, jR = (j + 4) % 5, (j + 1) % 5
            h = ((cur_m >> (4 - jL)) & 1) + ((cur_m >> (4 - jR)) & 1)
            u = ((prev_m >> (4 - j)) & 1) if prev_m is not None else 0
            d = ((next_m >> (4 - j)) & 1) if next_m is not None else 0
            s.append(h + u + d)
        return tuple(s)

    def valid_sig(s):
        return all(x >= 1 for x in s) and all(s[j] != s[(j + 1) % 5] for j in range(5))

    def diff_sig(s1, s2):
        return all(s1[j] != s2[j] for j in range(5))

    reach = {}
    reach[2] = {
        (r0, r1, row_sig5(None, r0, r1))
        for r0 in range(32) for r1 in range(32)
        if valid_sig(row_sig5(None, r0, r1))
    }
    for k in range(3, 9):
        nxt = set()
        for (rp, rc, sp) in reach[k - 1]:
            for rn in range(32):
                sc = row_sig5(rp, rc, rn)
                if valid_sig(sc) and diff_sig(sp, sc):
                    nxt.add((rc, rn, sc))
        reach[k] = nxt

    closable = {}
    for m in range(2, 9):
        cnt = 0
        for (rp, rc, sp) in reach[m]:
            sc = row_sig5(rp, rc, None)
            if valid_sig(sc) and diff_sig(sp, sc):
                cnt += 1
        closable[m] = cnt

    # Also verify meet-in-the-middle disjointness for m=6 (Reach_4) and m=8 (Reach_5)
    for m, rk in [(6, reach[4]), (8, reach[5])]:
        by_pair = {}
        for (a, b, s) in rk:
            by_pair.setdefault((a, b), []).append(s)
        joins = sum(
            1
            for (a, b), slist in by_pair.items() if (b, a) in by_pair
            for s1 in slist for s2 in by_pair[(b, a)] if diff_sig(s1, s2)
        )
        assert joins == 0, f"Unexpected middle join for C_5 x P_{m}"

    return {k: len(reach[k]) for k in range(2, 9)}, closable


def main():
    # 1. Verify positive constructions on all odd n in [5, 25], m in [3, 25]
    tested = 0
    for n in range(5, 26, 2):
        for m in range(3, 26):
            if m == 4 or (n, m) in {(5, 6), (5, 8)}:
                continue
            grid = construct_ptds(n, m)
            assert check_ptds_grid(n, m, grid), f"Construction FAILED for C_{n} □ P_{m}!"
            tested += 1
    print(f"[PASS] Positive constructions verified on all {tested} valid (n, m) pairs (odd 5<=n<=25, 3<=m<=25).")

    # 2. Verify universal P_4 obstruction
    nv, ne, nscc, nontriv, max_rk = verify_p4_obstruction()
    assert nv == 972 and ne == 2156 and nontriv == [586, 10] and max_rk == 6
    print(f"[PASS] Universal P_4 obstruction verified: {nv} valid triples, {ne} edges, "
          f"{nscc} SCCs (nontrivial: {nontriv}), max DAG rank {max_rk}, 100% bipartite.")

    # 3. Verify C_5 x P_m exact DP & meet-in-the-middle
    sizes, closable = verify_c5_exceptions()
    assert closable[2] == 0 and closable[4] == 0 and closable[6] == 0 and closable[8] == 0
    assert closable[3] > 0 and closable[5] > 0 and closable[7] > 0
    print(f"[PASS] Exact C_5 transfer-matrix DP verified: |Reach_2..5| = "
          f"{[sizes[k] for k in range(2, 6)]}, closable(m=2..8) = {[closable[m] for m in range(2, 9)]}.")
    print("ALL VERIFICATION CHECKS PASSED (0 errors).")


if __name__ == "__main__":
    main()
