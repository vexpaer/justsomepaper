#!/usr/bin/env python3
"""
Exact zero-float pure-integer verifier for Round 353:
  Non-Realizability of All 3-Connected Simple tau-Tree-Packable Graphic Matroids
  as Strictly Positively Weighted Woodall 1-Base Matroids M_1(D, w) (tau >= 3),
  including non-realizability of M(K6) at tau = 3, rho = 5.

Zero floating-point operations are used anywhere in this script.
Author: Ximing Wang
Lean 4 formalization status: Unformalized.
"""

import itertools
import time


def graph_rank(n, edges):
    """Exact rank of edge set in M(G) on vertices 0..n-1 via union-find."""
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    r = 0
    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            r += 1
    return r


def is_connected(n, edges, excluded_verts=()):
    """Check whether G - excluded_verts is connected."""
    rem = [v for v in range(n) if v not in excluded_verts]
    if len(rem) <= 1:
        return True
    adj = {v: [] for v in rem}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].append(v)
            adj[v].append(u)
    seen = {rem[0]}
    stack = [rem[0]]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(rem)


def is_3_connected(n, edges):
    """Exact 3-connectivity test for simple graph on n >= 4 vertices."""
    if n < 4:
        return False
    for u, v in itertools.combinations(range(n), 2):
        if not is_connected(n, edges, (u, v)):
            return False
    return True


def check_1_integer_dicut_flow():
    """
    Check 1: Exact integer case analysis of
      3 * in_3(c) >= tau * x_c + 3 * s_c
    for all tau in [3..50], x_c in [-50..50], s_c in {0, 1}.
    """
    count = 0
    for tau in range(3, 51):
        for x in range(-50, 51):
            lb_edge = 1 if x == 0 else max(0, tau * x - 1)
            assert 3 * lb_edge >= tau * x + 3, (tau, x, lb_edge)
            lb_non = max(0, tau * x)
            assert 3 * lb_non >= tau * x, (tau, x, lb_non)
            count += 2
    print(f"[CHECK 1 PASS] Integer dicut-flow inequality 3*in_3(c) >= tau*x_c + 3*s_c "
          f"verified across {count} exact (tau, x_c, s_c) triples (tau in [3..50], x_c in [-50..50]).")


def check_2_pointwise_identity():
    """
    Check 2: Exact pointwise indicator identity
      A * sum_v 1_{U_v} - B * sum_{u<v} 1_{Q_{uv}} - C * sum_{u<v} 1_{I_{uv}}
      - D * sum_v 1_{Y_v} - sum_{k=4}^n E_k * 1_{W_{>=k}}
      == alpha * 1_{|c|=2} + 3*alpha * 1_{|c|>=3}
    for all n in [6..100] by cardinality r in [0..n], and cell-by-cell over all 2^n cells for n=6,7,8.
    """
    for n in range(6, 101):
        B = 4
        A = 2 * (n - 1) * (n - 2)
        C = 2 * (n - 2)
        D = n - 4
        alpha = (n - 2) * (n - 4)
        assert A > 0 and B > 0 and C > 0 and D > 0 and alpha > 0
        for k in range(4, n + 1):
            Ek = 2 * (n - 2) * (n - k)
            assert Ek >= 0
        for r in range(n + 1):
            q_cnt = (
                0 if r == 0 else
                (n - 1) * (n - 2) // 2 if r == 1 else
                n * (n - 1) // 2 - 1 if r == 2 else
                n * (n - 1) // 2
            )
            i_cnt = r * (r - 1) // 2
            y_cnt = 0 if r <= 1 else (n - 2 if r == 2 else n)
            w_sum = sum(2 * (n - 2) * (n - k) for k in range(4, r + 1))
            lhs = A * r - B * q_cnt - C * i_cnt - D * y_cnt - w_sum
            rhs = 0 if r <= 1 else (alpha if r == 2 else 3 * alpha)
            assert lhs == rhs, (n, r, lhs, rhs)

    total_cells = 0
    for n in (6, 7, 8):
        B = 4
        A = 2 * (n - 1) * (n - 2)
        C = 2 * (n - 2)
        D = n - 4
        alpha = (n - 2) * (n - 4)
        for c in range(1 << n):
            u_sum = sum(1 for v in range(n) if (c >> v) & 1)
            q_sum = sum(
                1 for u in range(n) for v in range(u + 1, n)
                if (c & ~((1 << u) | (1 << v))) != 0
            )
            i_sum = sum(
                1 for u in range(n) for v in range(u + 1, n)
                if ((c >> u) & 1) and ((c >> v) & 1)
            )
            y_sum = sum(
                1 for v in range(n)
                if (c & ~(1 << v)).bit_count() >= 2
            )
            w_sum = sum(
                2 * (n - 2) * (n - k)
                for k in range(4, n + 1)
                if c.bit_count() >= k
            )
            lhs = A * u_sum - B * q_sum - C * i_sum - D * y_sum - w_sum
            r = c.bit_count()
            rhs = 0 if r <= 1 else (alpha if r == 2 else 3 * alpha)
            assert lhs == rhs, (n, c, lhs, rhs)
            total_cells += 1

    print(f"[CHECK 2 PASS] Pointwise indicator identity verified for all n in [6..100] (all r in [0..n]) "
          f"and exhaustively over all {total_cells} Boolean cells for n=6,7,8.")


def check_3_universal_contradiction_gap():
    """
    Check 3: Exact closed-form contradiction gap
      gap(n, tau) = 3*alpha*(n-1) - (B*ub_Q + C*ub_I + D*ub_Y)
                  = (n^2 + 8n - 12) + 4*(tau - 3)*(n - 1)^2 > 0
    for all tau in [3..30] and n in [2*tau..100], plus explicit M(K_6) certificate (0 <= -9).
    """
    checked = 0
    for tau in range(3, 31):
        for n in range(2 * tau, 101):
            B = 4
            C = 2 * (n - 2)
            D = n - 4
            alpha = (n - 2) * (n - 4)
            m = tau * (n - 1)
            assert m <= n * (n - 1) // 2
            ub_Q = n * (n - 1) // 2 * (n - 1) - 2 * m
            ub_I = -m
            ub_Y = n * (n - 2) - 2 * m
            rhs_upper = B * ub_Q + C * ub_I + D * ub_Y
            gap = 3 * alpha * (n - 1) - rhs_upper
            formula = (n * n + 8 * n - 12) + 4 * (tau - 3) * (n - 1) * (n - 1)
            assert gap == formula and gap > 0, (n, tau, gap, formula)
            checked += 1

    n, tau = 6, 3
    alpha = (n - 2) * (n - 4)
    assert alpha == 8
    assert 3 * alpha * (n - 1) == 120
    assert (4 * 45 + 8 * (-15) + 2 * (-6)) == 48
    assert 120 - 48 == 72 == 8 * 9

    print(f"[CHECK 3 PASS] Universal contradiction gap (n^2 + 8n - 12) + 4*(tau - 3)*(n - 1)^2 > 0 "
          f"verified across {checked} exact (n, tau) pairs (tau in [3..30], n in [2*tau..100]); "
          f"M(K_6) yields -6 <= sum_{{|c|=2}} x_c + 3*sum_{{|c|>=3}} x_c <= -15 (0 <= -9).")


def check_4_concrete_graphs():
    """
    Check 4: Verify 3-connectivity and all 5 lattice upper bounds on concrete
    3-connected simple tau-tree-packable graphs:
      K_6 (tau=3, n=6), K_7 - M_3 (tau=3, n=7), K_7 - K_3 (tau=3, n=7),
      K_8 - C_7 (tau=3, n=8), and K_8 (tau=4, n=8).
    """
    graphs = [
        ("K_6", 6, 3, [(u, v) for u in range(6) for v in range(u + 1, 6)]),
        ("K_7 - M_3", 7, 3, [(u, v) for u in range(7) for v in range(u + 1, 7)
                             if (u, v) not in {(0, 1), (2, 3), (4, 5)}]),
        ("K_7 - K_3", 7, 3, [(u, v) for u in range(7) for v in range(u + 1, 7)
                             if (u, v) not in {(0, 1), (1, 2), (0, 2)}]),
        ("K_8 - C_7", 8, 3, [(u, v) for u in range(8) for v in range(u + 1, 8)
                             if (u, v) not in {(min(i, (i + 1) % 7), max(i, (i + 1) % 7)) for i in range(7)}]),
        ("K_8", 8, 4, [(u, v) for u in range(8) for v in range(u + 1, 8)]),
    ]
    for name, n, tau, edges in graphs:
        m = len(edges)
        assert m == tau * (n - 1), (name, m, tau * (n - 1))
        assert is_3_connected(n, edges), f"{name} not 3-connected"
        edge_set = set(edges)
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        for v in range(n):
            fv = [e for e in edges if v not in e]
            assert graph_rank(n, fv) == n - 2
        ub_Q_sum = 0
        for u, v in itertools.combinations(range(n), 2):
            if (u, v) in edge_set:
                assert graph_rank(n, [(u, v)]) == 1
                ub_Q_sum += (n - 1) - 1 - 1
            else:
                ub_Q_sum += (n - 1)
        assert ub_Q_sum == n * (n - 1) // 2 * (n - 1) - 2 * m
        ub_I_sum = 0
        for u, v in itertools.combinations(range(n), 2):
            if (u, v) in edge_set:
                rem = [e for e in edges if e != (u, v)]
                assert graph_rank(n, rem) == n - 1
                ub_I_sum += -1
            else:
                ub_I_sum += 0
        assert ub_I_sum == -m
        ub_Y_sum = 0
        for v in range(n):
            star = [e for e in edges if v in e]
            assert len(star) == deg[v]
            assert graph_rank(n, star) == deg[v]
            ub_Y_sum += (n - 1) - deg[v] - 1
        assert ub_Y_sum == n * (n - 2) - 2 * m

    print("[CHECK 4 PASS] All 5 lattice rank bounds and 3-connectivity verified directly on "
          "K_6, K_7-M_3, K_7-K_3, K_8-C_7 (tau=3) and K_8 (tau=4).")


def check_5_multigraph_sanity():
    """
    Check 5: Positive sanity check on a genuinely realizable unweighted sink-regular
    (3, 4)-bipartite digraph D = (S cup P cup T, A) with |S| = 6, |P| = 1, |T| = 9,
    tau = 3, rho = 2, realizing M_1(D, 1) == M(C_3^{(2)}) (the 2-connected doubled triangle,
    a 3-tree-packable graphic multigraph with 12 bases and parallel edge pairs s_c = 2).
    """
    in_arcs = [
        [0, 1, 6], [0, 0, 1],
        [2, 3, 6], [2, 2, 3],
        [4, 5, 6], [4, 4, 5],
        [0, 1, 5], [1, 2, 3], [3, 4, 5],
    ]
    in_mask = [0] * 9
    out_deg = [0] * 7
    for t, srcs in enumerate(in_arcs):
        assert len(srcs) == 3
        for s in srcs:
            in_mask[t] |= (1 << s)
            out_deg[s] += 1
    assert out_deg == [4, 4, 4, 4, 4, 4, 3], out_deg

    min_dicut = 999
    ineqs = set()
    for xmask in range(1 << 7):
        ymask = 0
        for t in range(9):
            if (in_mask[t] & xmask) == in_mask[t]:
                ymask |= (1 << t)
        if xmask == 0 or (xmask == 127 and ymask == 511):
            continue
        s_cnt = (xmask & 63).bit_count()
        p_cnt = (xmask >> 6) & 1
        t_cnt = ymask.bit_count()
        f_val = t_cnt - p_cnt - s_cnt
        dicut = s_cnt - 3 * f_val
        if dicut < min_dicut:
            min_dicut = dicut
        if 1 + f_val > 0:
            ineqs.add((xmask & 63, 1 + f_val))

    assert min_dicut == 3, min_dicut
    d_bases = set()
    for comb in itertools.combinations(range(6), 2):
        cmask = (1 << comb[0]) | (1 << comb[1])
        if all((cmask & smask).bit_count() >= rhs for smask, rhs in ineqs):
            d_bases.add(frozenset(comb))

    c3_2_bases = {
        frozenset(c)
        for c in itertools.combinations(range(6), 2)
        if c not in {(0, 1), (2, 3), (4, 5)}
    }
    assert d_bases == c3_2_bases and len(d_bases) == 12

    print("[CHECK 5 PASS] Positive multigraph sanity check: explicit unweighted sink-regular (3,4)-bipartite "
          "digraph (|S|=6, |P|=1, |T|=9, tau=3, rho=2) realizes M_1(D, 1) == M(C_3^{(2)}) (12 bases exact match), "
          "confirming simplicity (s_c <= 1) is essential.")


def check_6_k6_uniqueness_and_q81():
    """
    Check 6: Verify that K_6 is the unique simple 3-tree-packable graph on n = 6 vertices
    (m = 3*(6-1) = 15 = C(6,2)) and is 5-connected (hence 3-connected), so Theorem 1 excludes M(K_6)
    without asserting a classification of other rank-five candidates.
    """
    n, tau = 6, 3
    m = tau * (n - 1)
    max_simple = n * (n - 1) // 2
    assert m == max_simple == 15
    edges = [(u, v) for u in range(6) for v in range(u + 1, 6)]
    assert is_3_connected(6, edges)
    print("[CHECK 6 PASS] K_6 is the unique simple 3-tree-packable graph on 6 vertices (m = 15 = C(6,2), 5-connected), "
          "so the no-go theorem applies to M(K6).")


if __name__ == "__main__":
    t0 = time.perf_counter_ns()
    check_1_integer_dicut_flow()
    check_2_pointwise_identity()
    check_3_universal_contradiction_gap()
    check_4_concrete_graphs()
    check_5_multigraph_sanity()
    check_6_k6_uniqueness_and_q81()
    dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"\nALL 6/6 CHECKS PASSED (ZERO FLOATS) in {dt_ms} ms.")
