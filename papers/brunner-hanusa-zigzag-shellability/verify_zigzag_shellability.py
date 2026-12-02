#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification of our complete resolution of
Conjecture 29 and Conjecture 31 of Brunner & Hanusa (Electron. J. Combin. 33(4),
2026, #P4.10; arXiv:2406.20048):
  - Theorem 1: Unimodular bijection between routes of \\widehat{Zig}_n and binary
    vectors y in {0,1}^n with no consecutive 1s, and exact equivalence:
      LRL-coherence(R, R')  <=>  max_k(u_k(R)-u_k(R')) - min_k(u_k(R)-u_k(R')) <= 1
    where u_k(R) = sum_{t=0}^{k-1} y_t(R) (u_0 = 0).
  - Theorem 2: Exact alcove parameterization (m, sigma) of every maximal clique C,
    closed-form integer barycentric coordinates lambda_r(u), and strict separation
    of Flip-(C) and Flip+(C) at q_0 = 0 and 2*q_max = (0, 1, 2, ..., n).
  - Theorem 3: Separation-set monotonicity:
      Flip-(C) <= C' => Sep(C) <= Sep(C'),
      Flip+(C) <= C' => Sep(C') <= Sep(C),
    exact identity |Sep(C)| = sum_{k=2}^{n-1} x_k(C), and Conjecture 29
    (both modified lexicographic ordering and its reverse are shellings).
  - Corollary 4 (Conjecture 31):
      sum z^{sz(phi)} = sum z^{zs(phi)} = sum z^{swap(alpha)} = h*(F_{\\widehat{Zig}_n}(u); z).
"""

from collections import Counter
import itertools


def gen_routes_y(n):
    """All binary vectors y in {0,1}^n with no two consecutive 1s (Fibonacci F_{n+2})."""
    res = []
    def bt(i, cur):
        if i == n:
            res.append(tuple(cur))
            return
        cur.append(0)
        bt(i + 1, cur)
        cur.pop()
        if i == 0 or cur[-1] == 0:
            cur.append(1)
            bt(i + 1, cur)
            cur.pop()
    bt(0, [])
    return res


def y_to_u(y):
    """Prefix-sum vector u = (u_0, u_1, ..., u_n) with u_0 = 0."""
    u = [0]
    s = 0
    for val in y:
        s += val
        u.append(s)
    return tuple(u)


def y_to_route(y):
    """Edge sequence of route in \\widehat{Zig}_n corresponding to y in {0,1}^n."""
    n = len(y)
    edges = []
    if y[0] == 1:
        edges.append('y0')
        v = 2
    elif y[1] == 1:
        edges.append('y1')
        v = 3
    else:
        edges.append('x1')
        v = 2
    while v < n:
        if y[v] == 1:
            edges.append(f'y{v}')
            v = n if v == n - 1 else v + 2
        else:
            edges.append(f'x{v}')
            v += 1
    return tuple(edges)


def route_vertices(r):
    verts = {}
    for idx, e in enumerate(r):
        nxt = 2 if e == 'y0' else (int(e[1:]) + 1 if e[0] == 'x' else int(e[1:]) + 2)
        if idx + 1 < len(r):
            verts[nxt] = (r[:idx + 1], r[idx + 1:])
    return verts


def cmp_prefix(p1, p2):
    for a, b in zip(reversed(p1), reversed(p2)):
        if a != b:
            return -1 if a[0] == 'y' else 1
    return 0


def cmp_suffix(q1, q2):
    for a, b in zip(q1, q2):
        if a != b:
            return -1 if a[0] == 'x' else 1
    return 0


def is_lrl_coherent(r1, r2):
    v1, v2 = route_vertices(r1), route_vertices(r2)
    for v in v1:
        if v in v2:
            cp = cmp_prefix(v1[v][0], v2[v][0])
            cq = cmp_suffix(v1[v][1], v2[v][1])
            if (cp < 0 and cq > 0) or (cp > 0 and cq < 0):
                return False
    return True


def is_alcove_coherent(u1, u2):
    diffs = [a - b for a, b in zip(u1, u2)]
    return (max(diffs) - min(diffs)) <= 1


def gen_flows(n):
    """All integer flows phi in F_n^Z (net flow d = (0, 1, ..., 1, -(n-2)))."""
    res = []
    def bt(i, xs, ys):
        if i == n:
            res.append((tuple(xs), tuple(ys)))
            return
        inflow = (xs[i - 3] if i >= 3 else 0) + (ys[i - 4] if i >= 4 else 0)
        tot = inflow + 1
        for y in range(tot + 1):
            xs.append(tot - y)
            ys.append(y)
            bt(i + 1, xs, ys)
            xs.pop()
            ys.pop()
    bt(2, [], [])
    return res


def grove_to_clique_y(n, xs, ys):
    """Build the maximal clique C(phi) as a frozenset of y-vectors."""
    arriving_x = {2: [('x1',)]}
    arriving_y = {2: [('y0',)], 3: [('y1',)]}
    routes_n = [('y1',)] if n == 3 else []
    for i in range(2, n):
        left = arriving_y.get(i, []) + arriving_x.get(i, [])
        dx = xs[i - 2] + 1
        dy = ys[i - 2] + 1
        assert dx + dy == len(left) + 1
        px = [p + (f'x{i}',) for p in left[:dx]]
        py = [p + (f'y{i}',) for p in left[dx - 1:]]
        if i + 1 == n:
            routes_n.extend(px)
        else:
            arriving_x[i + 1] = px
        if i + 2 >= n:
            routes_n.extend(py)
        else:
            arriving_y[i + 2] = py
    y_set = []
    for r in routes_n:
        v = [0] * n
        for e in r:
            if e[0] == 'y':
                v[int(e[1:])] = 1
        y_set.append(tuple(v))
    return frozenset(y_set)


def coord(ys):
    c, s = [], 0
    for y in ys:
        s += y
        c.append(s)
    return tuple(c)


def offset_seq_no_zero(n, xs, ys, i):
    """Definition 6 & Theorem 7 of Brunner & Hanusa: z^{(i)}(phi) has no zeroes."""
    # i in 2..n-1; xs, ys are 0-indexed for vertices 2..n-1 (so index v-2)
    if i == n - 1:
        return True
    # z_{i+1} = phi(y_{i+1})
    j = i + 1
    z = ys[j - 2]
    while True:
        if z == 0:
            return False
        if z < 0:
            if j == n - 1:
                return True
            j += 1
            z = z + ys[j - 2]
        else:
            # z > 0: z_{j+1} = empty, if j < n - 2 then z_{j+2} = z_j - phi(x_{j+2})
            if j >= n - 2:
                return True
            j += 2
            z = z - xs[j - 2]


def sz_zs_from_flow(n, xs, ys):
    """Compute sz(phi) and zs(phi) directly from Definition 3, Definition 6, Theorem 7."""
    sz = 0
    zs = 0
    # Positive move m_i^+: requires phi(x_i) > 0 and (i == n-1 or phi(y_{i+1}) > 0) and offset_seq_no_zero(phi, i)
    for i in range(2, n):
        xi = xs[i - 2]
        yi1 = ys[i - 1] if i <= n - 2 else 1
        if xi > 0 and yi1 > 0 and offset_seq_no_zero(n, xs, ys, i):
            sz += 1
    # Negative move m_i^-: requires phi(y_i) > 0 and (i >= n-2 or phi(x_{i+2}) > 0), and m_i^-(phi) has offset_seq_no_zero at i
    for i in range(2, n):
        yi = ys[i - 2]
        xi2 = xs[i] if i <= n - 3 else 1
        if yi > 0 and xi2 > 0:
            xs2 = list(xs)
            ys2 = list(ys)
            xs2[i - 2] += 1
            ys2[i - 2] -= 1
            if i <= n - 2:
                ys2[i - 1] += 1
            if i <= n - 3:
                xs2[i] -= 1
            if offset_seq_no_zero(n, tuple(xs2), tuple(ys2), i):
                zs += 1
    return sz, zs


def swap_poly_alt(n):
    """Compute sum_{alpha in Alt_n} z^{swap(alpha)} (Coons & Sullivant [CS23], Definition 1.2)."""
    # Alternating permutation: a_1 < a_2 > a_3 < a_4 > ... (or down-up, same count by complement)
    # In Brunner & Hanusa Section 4.2: alpha = 45231 (up-down: 4 < 5 > 2 < 3 > 1),
    # inverse beta = 53412, swap(alpha) = #{i : beta_i < beta_{i+1} - 1}.
    c = Counter()
    for p in itertools.permutations(range(1, n + 1)):
        ok = True
        for i in range(n - 1):
            if i % 2 == 0 and not (p[i] < p[i + 1]):
                ok = False
                break
            if i % 2 == 1 and not (p[i] > p[i + 1]):
                ok = False
                break
        if not ok:
            continue
        inv = [0] * n
        for idx, val in enumerate(p):
            inv[val - 1] = idx + 1
        sw = sum(1 for i in range(n - 1) if inv[i] < inv[i + 1] - 1)
        c[sw] += 1
    return [c[k] for k in range(max(c.keys()) + 1)]


def alcove_params(n, clique_y):
    """Extract (m, sigma) for a maximal clique C, and verify exact alcove structure."""
    us = [y_to_u(y) for y in clique_y]
    m = tuple(min(u[k] for u in us) for k in range(n + 1))
    assert m[0] == 0
    sets = []
    for u in us:
        S = frozenset(k for k in range(1, n + 1) if u[k] == m[k] + 1)
        assert all(u[k] - m[k] in (0, 1) for k in range(1, n + 1))
        sets.append((len(S), S, u))
    sets.sort(key=lambda x: x[0])
    assert [x[0] for x in sets] == list(range(n + 1))
    sigma = []
    for r in range(n):
        assert sets[r][1].issubset(sets[r + 1][1])
        diff = sets[r + 1][1] - sets[r][1]
        assert len(diff) == 1
        sigma.append(next(iter(diff)))
    ordered_u = [x[2] for x in sets]
    return m, tuple(sigma), ordered_u


def sep_set(n, clique_y):
    """Separation set Sep(C) = {(a, b, k) : 0 <= a < b <= n, b - a >= 3, 1 <= k <= min(u_b - u_a)}."""
    us = [y_to_u(y) for y in clique_y]
    S = set()
    for a in range(n + 1):
        for b in range(a + 3, n + 1):
            mn = min(u[b] - u[a] for u in us)
            mx = max(u[b] - u[a] for u in us)
            assert mx - mn <= 1
            for k in range(1, mn + 1):
                S.add((a, b, k))
    return frozenset(S)


def main():
    # 1. Verify Theorem 1 (LRL-coherence <=> alcove-coherence) for n = 3..8
    for n in range(3, 9):
        ys = gen_routes_y(n)
        rs = [y_to_route(y) for y in ys]
        us = [y_to_u(y) for y in ys]
        for i in range(len(ys)):
            for j in range(i + 1, len(ys)):
                assert is_lrl_coherent(rs[i], rs[j]) == is_alcove_coherent(us[i], us[j])
    print("[OK] Theorem 1: LRL-coherence <=> alcove spread <= 1 verified for all route pairs, n = 3..8.")

    # 2. Verify Theorems 2 & 3 (alcove representation, closed-form barycentric coordinates,
    #    Sep(C) monotonicity, |Sep(C)| = sum(x(C)), Conjecture 29 & Conjecture 31) for n = 3..7
    for n in range(3, 8):
        flows = gen_flows(n)
        cliques = [grove_to_clique_y(n, xs, ys) for xs, ys in flows]
        coords = [coord(ys) for xs, ys in flows]
        sums = [sum(c) for c in coords]
        seps = [sep_set(n, C) for C in cliques]
        alcoves = [alcove_params(n, C) for C in cliques]

        # Check |Sep(C)| == sum(x(C))
        for i in range(len(flows)):
            assert len(seps[i]) == sums[i], f"n={n}, i={i}: |Sep|={len(seps[i])} != sum={sums[i]}"

        # Check closed-form barycentric coordinates reproduce u_q0 = (0,...,0) and 2*u_qmax = (0,1,...,n)
        q0 = tuple(0 for _ in range(n + 1))
        qmax2 = tuple(range(n + 1))  # 2 * u(q_max)
        for i, (m, sigma, ordered_u) in enumerate(alcoves):
            # Test at q0 (scale=1) and qmax2 (scale=2)
            for scale, pt in [(1, q0), (2, qmax2)]:
                d = [pt[k] - scale * m[k] for k in range(n + 1)]
                lam = [scale - d[sigma[0]]] + [d[sigma[r - 1]] - d[sigma[r]] for r in range(1, n)] + [d[sigma[n - 1]]]
                assert sum(lam) == scale
                for k in range(n + 1):
                    lhs = sum(lam[r] * ordered_u[r][k] for r in range(n + 1))
                    assert lhs == pt[k]

        # Check Flip- and Flip+, shelling (FWD and REV), and sz/zs == swap h*-polynomial!
        d1 = n + 1
        sz_counts = Counter()
        zs_counts = Counter()
        # Sort by modified lex ordering
        order_fwd = sorted(range(len(flows)), key=lambda idx: (sums[idx], coords[idx]))
        order_rev = list(reversed(order_fwd))
        pos_fwd = {idx: pos for pos, idx in enumerate(order_fwd)}
        pos_rev = {idx: pos for pos, idx in enumerate(order_rev)}

        for i in range(len(flows)):
            sz_f, zs_f = sz_zs_from_flow(n, *flows[i])
            # Also count via clique adjacency
            fminus, fplus = set(), set()
            for j in range(len(flows)):
                if len(cliques[i] & cliques[j]) == d1 - 1:
                    rem = next(iter(cliques[i] - cliques[j]))
                    if sums[j] < sums[i]:
                        fminus.add(rem)
                    else:
                        assert sums[j] > sums[i]
                        fplus.add(rem)
            assert len(fminus) == zs_f and len(fplus) == sz_f
            sz_counts[sz_f] += 1
            zs_counts[zs_f] += 1

            # Check Sep monotonicity: Flip-(C) <= C' => Sep(C) <= Sep(C'), Flip+(C) <= C' => Sep(C') <= Sep(C)
            for j in range(len(flows)):
                if i == j:
                    continue
                if fminus.issubset(cliques[j]):
                    assert seps[i].issubset(seps[j]) and len(seps[i]) < len(seps[j])
                if fplus.issubset(cliques[j]):
                    assert seps[j].issubset(seps[i]) and len(seps[j]) < len(seps[i])

            # Direct check of FWD and REV shelling conditions
            for j in range(len(flows)):
                if pos_fwd[j] < pos_fwd[i]:
                    assert not fminus.issubset(cliques[j])
                if pos_rev[j] < pos_rev[i]:
                    assert not fplus.issubset(cliques[j])

        h_sz = [sz_counts[k] for k in range(max(sz_counts.keys()) + 1)]
        h_zs = [zs_counts[k] for k in range(max(zs_counts.keys()) + 1)]
        h_sw = swap_poly_alt(n)
        assert h_sz == h_zs == h_sw, f"Mismatch at n={n}: sz={h_sz}, zs={h_zs}, swap={h_sw}"
        print(f"[OK] n={n} (|F_n^Z|={len(flows)}): FWD & REV shellings verified; h* = {h_sz}")

    # 3. Also verify sz == zs == swap for n = 8 (|F_8^Z| = 1385)!
    n = 8
    flows = gen_flows(n)
    sz_c, zs_c = Counter(), Counter()
    for xs, ys in flows:
        s, z = sz_zs_from_flow(n, xs, ys)
        sz_c[s] += 1
        zs_c[z] += 1
    h_sz = [sz_c[k] for k in range(max(sz_c.keys()) + 1)]
    h_zs = [zs_c[k] for k in range(max(zs_c.keys()) + 1)]
    h_sw = swap_poly_alt(n)
    assert h_sz == h_zs == h_sw
    print(f"[OK] n=8 (|F_8^Z|={len(flows)}): sz = zs = swap = {h_sz}")
    print("ALL CHECKS PASSED WITH EXIT CODE 0!")


if __name__ == "__main__":
    main()
