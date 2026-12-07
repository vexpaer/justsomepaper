#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification for MathOverflow 514865:
"Snake-in-the-box with bounded covering radius" (Agelos, Sep 2, 2026).

Verifies:
  Suite 1: All 24 induced paths I_r(t), O_r(t) in Q_4, exact intersection law,
           and universal covering radius <= 3 (and <= 3 after boundary tip deletion).
  Suite 2: Binary reflected Gray code bijection & exact arithmetic adjacency
           g(i) ~ g(j) <=> i != j and |i - j| < lowbit(i + j + 1) for m = 1..8.
  Suite 3: Glagolev-Evdokimov recursive 5-coloring of H and boundary palette
           invariants for k = 1..8 (M = 2..256).
  Suite 4: Assembled induced cycles (coils) C_n in Q_n for n = 2..12:
           vertex distinctness, exact induced degree 2 (zero chords), BFS covering radius <= 3.
  Suite 5: Assembled induced paths (snakes) P_n in Q_n for n = 2..12:
           vertex distinctness, exact induced degrees (1 at ends, 2 interior), BFS covering radius <= 3.
"""

from collections import deque

# ---------------------------------------------------------------------------
# 1. Explicit 24 induced paths in Q_4 = Q_2 x Q_2
#    Roots: r0 = 0 (0000), r1 = 1 (0001)
#    Tips:  t0 = 2, t1 = 3, t2 = 12, t3 = 13, t4 = 14, t5 = 15
#    Disjoint interior 2-cubes: A = {4,5,6,7} (for I), B = {8,9,10,11} (for O)
# ---------------------------------------------------------------------------
ROOTS = [0, 1]
TIPS = [2, 3, 12, 13, 14, 15]

I_PATHS = {
    (0, 0): [2, 0],
    (0, 1): [3, 7, 6, 4, 0],
    (0, 2): [12, 4, 0],
    (0, 3): [13, 5, 4, 0],
    (0, 4): [14, 6, 4, 0],
    (0, 5): [15, 7, 6, 4, 0],
    (1, 0): [2, 6, 7, 5, 1],
    (1, 1): [3, 1],
    (1, 2): [12, 4, 5, 1],
    (1, 3): [13, 5, 1],
    (1, 4): [14, 6, 7, 5, 1],
    (1, 5): [15, 7, 5, 1],
}

O_PATHS = {
    (0, 0): [0, 2],
    (0, 1): [0, 8, 9, 11, 3],
    (0, 2): [0, 8, 12],
    (0, 3): [0, 8, 9, 13],
    (0, 4): [0, 8, 10, 14],
    (0, 5): [0, 8, 9, 11, 15],
    (1, 0): [1, 9, 8, 10, 2],
    (1, 1): [1, 3],
    (1, 2): [1, 9, 8, 12],
    (1, 3): [1, 9, 13],
    (1, 4): [1, 9, 8, 10, 14],
    (1, 5): [1, 9, 11, 15],
}

BASE_CYCLES = {
    2: [0, 1, 3, 2],
    3: [0, 1, 3, 7, 6, 4],
    4: [0, 1, 3, 7, 15, 14, 12, 8],
}

BASE_PATHS = {
    2: [0, 1, 3],
    3: [0, 1, 3, 7, 6],
    4: [0, 1, 3, 7, 15, 14, 12],
}


def hamming(u: int, v: int) -> int:
    return bin(u ^ v).count("1")


def lowbit(n: int) -> int:
    assert n > 0
    return n & -n


def gray(i: int) -> int:
    return i ^ (i >> 1)


def is_induced_path_list(path):
    L = len(path)
    if L < 2 or len(set(path)) != L:
        return False
    for i in range(L):
        for j in range(i + 1, L):
            d = hamming(path[i], path[j])
            if j == i + 1:
                if d != 1:
                    return False
            else:
                if d == 1:
                    return False
    return True


def bfs_covering_radius(n: int, verts) -> int:
    N = 1 << n
    dist = [-1] * N
    q = deque(verts)
    for u in verts:
        dist[u] = 0
    while q:
        u = q.popleft()
        for bit in range(n):
            w = u ^ (1 << bit)
            if dist[w] == -1:
                dist[w] = dist[u] + 1
                q.append(w)
    assert min(dist) >= 0
    return max(dist)


# Glagolev-Evdokimov recursive 5-coloring
PERM = [3, 4, 1, 0, 2]
SWAP01 = [1, 0, 2, 3, 4]


def ge_coloring(k: int):
    """Proper 5-coloring of H on {1, ..., 2^k - 1} with boundary palettes {0,1,2} and {0,3,4}."""
    if k == 0:
        return {}
    if k == 1:
        return {1: 0}
    prev = ge_coloring(k - 1)
    half = 1 << (k - 1)
    M = 1 << k
    raw = {}
    for x in range(1, half):
        raw[x] = prev[x]
    raw[half] = 1
    for x in range(1, half):
        raw[M - x] = PERM[prev[x]]
    return {x: SWAP01[v] for x, v in raw.items()}


def assemble_cycle(n: int):
    if n in BASE_CYCLES:
        return list(BASE_CYCLES[n])
    m = n - 4
    assert m >= 1
    N = 1 << (m - 1)
    col = ge_coloring(m - 1)
    cyc = []
    for i in range(2 * N):
        b = gray(i)
        if i == 0:
            p = I_PATHS[(0, 5)]
        elif i == 2 * N - 1:
            p = O_PATHS[((N - 1) % 2, 5)]
        elif i % 2 == 1:
            x = (i + 1) // 2
            p = O_PATHS[((x - 1) % 2, col[x])]
        else:
            x = i // 2
            p = I_PATHS[(x % 2, col[x])]
        for v in p:
            cyc.append(v | (b << 4))
    return cyc


def assemble_path(n: int):
    if n in BASE_PATHS:
        return list(BASE_PATHS[n])
    # Delete the two boundary copies of tip t5 = 15 (first vertex of layer 0, last vertex of layer 2N-1)
    cyc = assemble_cycle(n)
    assert (cyc[0] & 15) == 15 and (cyc[-1] & 15) == 15
    return cyc[1:-1]


def verify_suite_1():
    print("=== Suite 1: 24 Q_4 Paths, Exact Intersection Law & Covering Radius ===")
    max_cr = 0
    for ri in range(2):
        for ti in range(6):
            pI = I_PATHS[(ri, ti)]
            pO = O_PATHS[(ri, ti)]
            assert pI[0] == TIPS[ti] and pI[-1] == ROOTS[ri]
            assert pO[0] == ROOTS[ri] and pO[-1] == TIPS[ti]
            assert is_induced_path_list(pI), f"I({ri},{ti}) not induced"
            assert is_induced_path_list(pO), f"O({ri},{ti}) not induced"
            crI = bfs_covering_radius(4, pI)
            crO = bfs_covering_radius(4, pO)
            assert crI <= 3 and crO <= 3
            max_cr = max(max_cr, crI, crO)
    for ri in range(2):
        for ti in range(6):
            for si in range(2):
                for tj in range(6):
                    inter = set(I_PATHS[(ri, ti)]) & set(O_PATHS[(si, tj)])
                    exp = ({ROOTS[ri]} if ri == si else set()) | ({TIPS[ti]} if ti == tj else set())
                    assert inter == exp, f"Intersection mismatch ({ri},{ti}) vs ({si},{tj})"
    # Also verify trimmed boundary paths (deleting tip 15) still have covering radius <= 3 in Q_4
    for ri in range(2):
        assert bfs_covering_radius(4, I_PATHS[(ri, 5)][1:]) <= 3
        assert bfs_covering_radius(4, O_PATHS[(ri, 5)][:-1]) <= 3
    print(f"  PASSED: All 24 paths induced, 144/144 intersection checks exact, max Q_4 cr = {max_cr} <= 3.")


def verify_suite_2():
    print("=== Suite 2: Gray Code Bijection & Arithmetic Adjacency Law (m = 1..8) ===")
    for m in range(1, 9):
        M = 1 << m
        gs = [gray(i) for i in range(M)]
        assert len(set(gs)) == M and min(gs) == 0 and max(gs) == M - 1
        for i in range(M):
            for j in range(i + 1, M):
                adj = (hamming(gs[i], gs[j]) == 1)
                arith = (j - i < lowbit(i + j + 1))
                assert adj == arith, f"Gray adj mismatch at m={m}, i={i}, j={j}"
    print("  PASSED: Exact bijection and arithmetic adjacency law for all m = 1..8.")


def verify_suite_3():
    print("=== Suite 3: Glagolev-Evdokimov 5-Coloring of H (k = 1..8) ===")
    for k in range(1, 9):
        M = 1 << k
        col = ge_coloring(k)
        assert len(col) == M - 1
        assert all(v in (0, 1, 2, 3, 4) for v in col.values())
        # Check boundary palette invariants
        p = 1
        while p <= M // 2:
            assert col[p] in (0, 1, 2), f"Left palette fail at k={k}, p={p}"
            assert col[M - p] in (0, 3, 4), f"Right palette fail at k={k}, p={p}"
            p <<= 1
        # Check proper coloring of H
        for x in range(1, M):
            for y in range(x + 1, M):
                if y - x <= lowbit(x + y):
                    assert col[x] != col[y], f"H conflict at k={k}, x={x}, y={y}"
    print("  PASSED: Proper 5-coloring & boundary invariants verified up to M = 256.")


def verify_suite_4():
    print("=== Suite 4: Assembled Induced Cycles C_n in Q_n (n = 2..12) ===")
    for n in range(2, 13):
        cyc = assemble_cycle(n)
        L = len(cyc)
        assert L >= 4 and len(set(cyc)) == L
        cyc_set = set(cyc)
        for idx in range(L):
            u = cyc[idx]
            nxt = cyc[(idx + 1) % L]
            assert hamming(u, nxt) == 1
            deg = sum(1 for bit in range(n) if (u ^ (1 << bit)) in cyc_set)
            assert deg == 2, f"Chord at Q_{n}, idx={idx}, deg={deg}"
        cr = bfs_covering_radius(n, cyc)
        assert cr <= 3
        print(f"  Q_{n:2d}: |C_n| = {L:4d}/{1<<n:4d} ({L/(1<<n):.4f}), exact covering radius = {cr} <= 3")
    print("  PASSED: All induced cycles C_2..C_12 verified chordless and 3-dense.")


def verify_suite_5():
    print("=== Suite 5: Assembled Induced Paths P_n in Q_n (n = 2..12) ===")
    for n in range(2, 13):
        path = assemble_path(n)
        L = len(path)
        assert L >= 3 and len(set(path)) == L
        pset = set(path)
        for idx in range(L):
            u = path[idx]
            if idx + 1 < L:
                assert hamming(u, path[idx + 1]) == 1
            deg = sum(1 for bit in range(n) if (u ^ (1 << bit)) in pset)
            exp_deg = 1 if (idx == 0 or idx == L - 1) else 2
            assert deg == exp_deg, f"Chord at path Q_{n}, idx={idx}, deg={deg} != {exp_deg}"
        cr = bfs_covering_radius(n, path)
        assert cr <= 3
        print(f"  Q_{n:2d}: |P_n| = {L:4d}/{1<<n:4d} ({L/(1<<n):.4f}), exact covering radius = {cr} <= 3")
    print("  PASSED: All induced paths P_2..P_12 verified chordless and 3-dense.")


if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    verify_suite_5()
    print("\nALL 5 VERIFICATION SUITES PASSED!")
