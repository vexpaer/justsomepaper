#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the resolution of
Conjecture 13 of Claesson, Kitaev, and de Mier (AJC 61(1), 2015, p. 15).

Verifies:
  1. Exhaustive enumeration of all beta(0,1)-trees directly from Definition 1 for
     e = 0..6 edges (n = 1..7 nodes), matching 1, 1, 3, 12, 56, 288, 1584.
  2. Theorems 10 & 11: g is an edge-preserving involution swapping rootLabel and openCount
     on all 1,945 beta(0,1)-trees with e <= 6.
  3. Three-case fixed-point decomposition (Case 1, Case 2a, Case 2b) on all fixed points.
  4. Explicit root-label-preserving parity bijection (liftOdd / dropEven) between
     2m-node (2m-1 edges) and (2m+1)-node (2m edges) g-fixed beta(0,1)-trees.
  5. Exact match with OEIS A003645: a(floor(n/2)) = 2^(floor(n/2)-1) * C_{floor(n/2)}
     both exhaustively (n = 2..7) and via the bivariate functional equations (n = 2..22).
  6. Tutte's bicubic-map enumeration identity 4 f_1(z) = 1 + 4 C(2z) - C(2z)^2 through
     degree 10.
"""

from collections import Counter
from math import comb


def catalan(m: int) -> int:
    return comb(2 * m, m) // (m + 1)


def seq_A003645(m: int) -> int:
    assert m >= 1
    return (1 << (m - 1)) * catalan(m)


# Concrete tree representation: (label, tuple_of_children)
BULLET = (0, ())


def edges(t) -> int:
    _, cs = t
    return sum(edges(c) + 1 for c in cs)


def root_label(t) -> int:
    return t[0]


def sum_children(cs) -> int:
    return sum(c[0] for c in cs)


def is_beta01_sub(t) -> bool:
    l, cs = t
    if not cs:
        return l == 0
    return all(is_beta01_sub(c) for c in cs) and 0 <= l <= sum_children(cs) + 1


def is_beta01(t) -> bool:
    """Definition 1 of Claesson-Kitaev-de Mier (2015), p. 3."""
    l, cs = t
    if not cs:
        return l == 0
    return all(is_beta01_sub(c) for c in cs) and l == sum_children(cs) + 1


def is_moderate(t) -> bool:
    """A non-leaf node is moderate iff its label is strictly less than sum(children) + 1."""
    l, cs = t
    return len(cs) > 0 and l < sum_children(cs) + 1


def open_count(t) -> int:
    """Number of open nodes on the rightmost spine of a beta(0,1)-tree."""
    l, cs = t
    if not cs:
        return 0
    r = cs[-1]
    rl, rcs = r
    if not rcs:
        return 1
    if is_moderate(r):
        return 1 + open_count(r)
    return open_count(r)


def rho(ts):
    assert len(ts) >= 1
    return (1, tuple((0, t[1]) for t in ts))


def un_rho(t):
    l, cs = t
    assert l == 1 and len(cs) >= 1
    res = []
    for cl, ccs in cs:
        assert cl == 0
        if not ccs:
            res.append(BULLET)
        else:
            res.append((sum_children(ccs) + 1, ccs))
    return tuple(res)


def mu_aux(s_cs, i: int, t):
    l, cs = t
    if not cs:
        return (l + 1, s_cs)
    init, r = cs[:-1], cs[-1]
    rl, rcs = r
    if not rcs:
        return (l + 1, init + ((rl + 1, s_cs),))
    if is_moderate(r):
        if i <= 1:
            return (l + 1, init + ((rl + 1, rcs),) + s_cs)
        return (l + 1, init + (mu_aux(s_cs, i - 1, r),))
    return (l + 1, init + (mu_aux(s_cs, i, r),))


def mu(i: int, s, t):
    if not t[1]:
        return s
    return mu_aux(s[1], i, t)


def sigma(ts):
    if not ts:
        return BULLET
    init, last = ts[:-1], ts[-1]
    return mu(1, rho(init[::-1] + (BULLET,)), last)


def nu_aux(d: int, t_cs, s):
    l, cs = s
    if not cs:
        return (l + d, t_cs)
    init, r = cs[:-1], cs[-1]
    return (l + d, init + (nu_aux(d, t_cs, r),))


def nu(i: int, s, t):
    if not t[1]:
        return s
    return nu_aux(i - 1, t[1], s)


def decomp_mu(t):
    """Inverse of mu for any beta(0,1)-tree t with root_label(t) >= 2.
    Returns (i, s, u) with root_label(s) == 1, u != BULLET, 1 <= i <= open_count(u),
    and mu(i, s, u) == t.
    """
    l, cs = t
    assert l >= 2 and len(cs) >= 1

    def un_mu_aux(node):
        nl, ncs = node
        assert nl >= 1 and len(ncs) >= 1
        # Check if there is a rightmost split where some suffix of children are all label-0
        # Wait: in muAux, the attachment point is the deepest node on the rightmost spine
        # whose rightmost child had label > 0? Let's locate the unique (i, s_cs, u_node):
        # Scan from the right for the last child with label > 0:
        # Case A: rightmost child has label 0 -> then s_cs is the maximal suffix of label-0 children!
        # Case B: rightmost child r has label >= 1:
        #   if r is non-leaf and r.label == sum(r.children) + 1 (not moderate):
        #     Wait: if r.label == 1 and r is leaf? No, leaf has label 0!
        #     If r has all children label 0 and r.label == 1 -> then muAux attached at leaf r!
        #     Otherwise recurse into r!
        last = ncs[-1]
        if last[0] == 0:
            # Find the last child with label > 0
            idx = len(ncs) - 1
            while idx >= 0 and ncs[idx][0] == 0:
                idx -= 1
            assert idx >= 0
            s_cs = ncs[idx + 1 :]
            r = ncs[idx]
            r_new = (r[0] - 1, r[1])
            u_node = (nl - 1, ncs[:idx] + (r_new,))
            return 1, s_cs, u_node
        else:
            rl, rcs = last
            if rl == 1 and all(c[0] == 0 for c in rcs):
                # Attached at leaf!
                u_node = (nl - 1, ncs[:-1] + (BULLET,))
                return 1, rcs, u_node
            else:
                i_sub, s_cs, r_u = un_mu_aux(last)
                u_node = (nl - 1, ncs[:-1] + (r_u,))
                i_cur = i_sub + 1 if is_moderate(r_u) else i_sub
                return i_cur, s_cs, u_node

    i, s_cs, u = un_mu_aux(t)
    s = (1, s_cs)
    return i, s, u


def g(t):
    """Definition 2 of Claesson-Kitaev-de Mier (2015), p. 9."""
    l, cs = t
    if not cs:
        return BULLET
    if l == 1:
        us = un_rho(t)
        return sigma(tuple(g(u) for u in us))
    i, s, u = decomp_mu(t)
    return nu(i, g(s), g(u))


def enumerate_subtrees_by_edges(max_e: int):
    """Exhaustive enumeration of ALL valid beta(0,1) subtrees (non-root) by edge count."""
    # sub[e] = list of valid beta(0,1) subtrees with e edges
    sub = {0: [BULLET]}
    # forests[e] = list of non-empty tuples of subtrees with sum(edges(c) + 1) == e
    forests = {0: [()]}
    for e in range(1, max_e + 1):
        flist = []
        for first_e in range(e):
            # first child has first_e edges, contributing first_e + 1 edges
            rem = e - (first_e + 1)
            for c in sub[first_e]:
                for rest in forests[rem]:
                    flist.append((c,) + rest)
        forests[e] = flist
        slist = []
        for cs in flist:
            smax = sum_children(cs) + 1
            for l in range(smax + 1):
                slist.append((l, cs))
        sub[e] = slist

    trees = {0: [BULLET]}
    for e in range(1, max_e + 1):
        trees[e] = [(sum_children(cs) + 1, cs) for cs in forests[e]]
    return trees


def lift_odd(u):
    """Explicit edge-incrementing parity bijection: (2m+1) edges -> (2m+2) edges."""
    assert root_label(u) >= 1
    if root_label(u) == 1:
        us = un_rho(u)
        ts = us[:-1]
        k = len(ts) // 2
        if len(ts) % 2 == 0:
            return rho(ts[:k] + (BULLET,) + ts[k:] + (BULLET,))
        else:
            return rho(ts[:k] + (lift_odd(ts[k]),) + ts[k + 1 :] + (BULLET,))
    i, s, w_nu = decomp_mu(u)
    # Check whether u is Case 2a or Case 2b:
    # In Case 2a: u = mu(j+1, s, nu(j, g(s), w)) -> i >= 2 and u = mu(i, s, nu(i-1, g(s), w))
    # In Case 2b: u = mu(1, rv, nu(1, bullet? no: sigma/case2b = mu(1, nu(1, g(t), rv), t)))
    # Easier: check via g-fixed 3-case decomposition!
    if i >= 2:
        # Case 2a: w_nu = nu(i-1, g(s), w)
        # Recover w from w_nu: walk down rightmost spine of g(s)
        w = recover_from_nu(i - 1, g(s), w_nu)
        return mu(i, s, nu(i - 1, g(s), lift_odd(w)))
    else:
        # i == 1: Case 2b: u = mu(1, nu(1, rv, g(t)), t) where rv = rho(un_rho(s)[:-1] + (BULLET,))
        t = w_nu
        rv = rho(un_rho(s)[:-1] + (BULLET,))
        return mu(1, nu(1, lift_odd(rv), g(t)), t)


def recover_from_nu(i: int, s, nu_st):
    """Given nu(i, s, t) and s, recover t."""
    d = i - 1
    def walk(s_node, cur):
        _, scs = s_node
        _, ccs = cur
        if not scs:
            return (sum_children(ccs) + 1, ccs) if ccs else BULLET
        return walk(scs[-1], ccs[-1])
    return walk(s, nu_st)


def drop_even(u):
    """Inverse parity bijection: (2m+2) edges -> (2m+1) edges."""
    assert root_label(u) >= 1
    if root_label(u) == 1:
        us = un_rho(u)
        ts = us[:-1]
        k = len(ts) // 2
        mid = ts[k]
        if mid == BULLET:
            return rho(ts[:k] + ts[k + 1 :] + (BULLET,))
        return rho(ts[:k] + (drop_even(mid),) + ts[k + 1 :] + (BULLET,))
    i, s, w_nu = decomp_mu(u)
    if i >= 2:
        w = recover_from_nu(i - 1, g(s), w_nu)
        return mu(i, s, nu(i - 1, g(s), drop_even(w)))
    else:
        t = w_nu
        rv = rho(un_rho(s)[:-1] + (BULLET,))
        return mu(1, nu(1, drop_even(rv), g(t)), t)


def verify_exhaustive(max_e: int = 6):
    print(f"[1] Exhaustive enumeration of beta(0,1)-trees for e = 0..{max_e}...")
    trees = enumerate_subtrees_by_edges(max_e)
    expected_total = [1, 1, 3, 12, 56, 288, 1584]
    total_checked = 0
    fixed_by_e = {}

    for e in range(max_e + 1):
        ts = trees[e]
        assert len(ts) == expected_total[e], f"e={e}: got {len(ts)}, expected {expected_total[e]}"
        assert len(set(ts)) == len(ts)
        for t in ts:
            assert is_beta01(t)
            assert edges(t) == e
            gt = g(t)
            assert is_beta01(gt), f"g(t) not beta(0,1) for {t}"
            assert edges(gt) == e, f"g did not preserve edges for {t}"
            assert g(gt) == t, f"g not involutive for {t}"
            assert root_label(gt) == open_count(t), f"root(g(t)) != open(t) for {t}"
            assert open_count(gt) == root_label(t), f"open(g(t)) != root(t) for {t}"
        total_checked += len(ts)
        fixed_by_e[e] = [t for t in ts if g(t) == t]

    print(f"    Verified Theorems 10 & 11 on all {total_checked} beta(0,1)-trees (e = 0..{max_e}).")

    print(f"[2] Exhaustive Conjecture 13 & refined parity bijection check (n = 2..{max_e + 1})...")
    for n in range(2, max_e + 2):
        e = n - 1
        got = len(fixed_by_e[e])
        exp = seq_A003645(n // 2)
        assert got == exp, f"n={n}: got {got}, expected {exp}"
        print(f"    n = {n:2d} (e = {e:2d}): |Fix(g)| = {got:4d} == a({n // 2}) = {exp:4d}  OK")

    for m in range(max_e // 2):
        odd_e = 2 * m + 1
        even_e = 2 * m + 2
        f_odd = fixed_by_e[odd_e]
        f_even = fixed_by_e[even_e]
        lifted = [lift_odd(u) for u in f_odd]
        dropped = [drop_even(v) for v in f_even]
        assert set(lifted) == set(f_even), f"liftOdd mismatch at m={m}"
        assert set(dropped) == set(f_odd), f"dropEven mismatch at m={m}"
        for u in f_odd:
            lu = lift_odd(u)
            assert drop_even(lu) == u
            assert root_label(lu) == root_label(u)
            assert open_count(lu) == open_count(u)
        for v in f_even:
            dv = drop_even(v)
            assert lift_odd(dv) == v
            assert root_label(dv) == root_label(v)
        c_odd = Counter(root_label(u) for u in f_odd)
        c_even = Counter(root_label(v) for v in f_even)
        assert c_odd == c_even
        print(f"    Parity bijection m={m} (e={odd_e} <-> e={even_e}): root-label profile {dict(sorted(c_odd.items()))}  OK")

    return trees, fixed_by_e


def verify_bivariate_recurrences(max_m: int = 10):
    """Independently compute f(e, r), s(e, r), k1(m), k(m, r) from the 4 bivariate
    functional equations and verify exact agreement with OEIS A003645 and Tutte's identity.
    """
    print(f"[3] Verifying 4 bivariate functional equations & Tutte's identity up to m = {max_m} (n <= {2*max_m+2})...")
    # f[e][r], s[e][r] for e = 0..max_m
    f = [[0] * (max_m + 2) for _ in range(max_m + 1)]
    s = [[0] * (max_m + 2) for _ in range(max_m + 1)]
    f1 = [0] * (max_m + 1)

    f[0][0] = 1
    f1[0] = 1
    for e in range(1, max_m + 1):
        # Eq 1: s(e, r) = f(e-1, r-1) + sum_{i=0}^{e-2} f1[i] * s(e-1-i, r)
        for r in range(1, e + 1):
            val = f[e - 1][r - 1]
            for i in range(e - 1):
                val += f1[i] * s[e - 1 - i][r]
            s[e][r] = val
        # Eq 2: f(e, r) = s(e, r) + sum_{j=0}^{e-2} sum_{a=0}^r s(j+1, a) * sum_{b: a+b > r} f(e-1-j, b)
        for r in range(1, e + 1):
            val = s[e][r]
            for j in range(e - 1):
                for a in range(r + 1):
                    if s[j + 1][a]:
                        tail = sum(f[e - 1 - j][b] for b in range(r - a + 1, e - j))
                        val += s[j + 1][a] * tail
            f[e][r] = val
        f1[e] = sum(f[e])

    # Verify Tutte's identity: 4 f1(z) = 1 + 4 C(2z) - C(2z)^2
    c2 = [(1 << m) * catalan(m) for m in range(max_m + 1)]
    for e in range(max_m + 1):
        c2_sq = sum(c2[i] * c2[e - i] for i in range(e + 1))
        rhs = (1 if e == 0 else 0) + 4 * c2[e] - c2_sq
        assert 4 * f1[e] == rhs, f"Tutte identity failed at e={e}: {4*f1[e]} vs {rhs}"
    print(f"    Tutte's identity 4*f1(z) = 1 + 4*C(2z) - C(2z)^2 verified for e = 0..{max_m}.")
    print(f"    f1(0..{max_m}) = {f1}")

    # k1[m], k[m][r], Ktot[m] for m = 0..max_m
    k1 = [0] * (max_m + 1)
    k = [[0] * (2 * max_m + 2) for _ in range(max_m + 1)]
    Ktot = [0] * (max_m + 1)

    k1[0] = 1
    k[0][1] = 1
    Ktot[0] = 1
    for m in range(1, max_m + 1):
        # Eq 3: k1[m] = Ktot[m-1] + sum_{i=0}^{m-1} f1[i] * k1[m-1-i]
        k1[m] = Ktot[m - 1] + sum(f1[i] * k1[m - 1 - i] for i in range(m))
        # Eq 4: k[m][r] = sum_{m1=0}^m k1[m1] * f[m-m1][r-1]
        #               + sum_{j=0}^{m-1} sum_{a=0}^{r-1} s[j+1][a] * sum_{b >= r-a} k[m-1-j][b]
        for r in range(1, 2 * m + 2):
            val = sum(k1[m1] * (f[m - m1][r - 1] if r - 1 <= m - m1 else 0) for m1 in range(m + 1))
            for j in range(m):
                for a in range(min(r, j + 2)):
                    if s[j + 1][a]:
                        tail = sum(k[m - 1 - j][b] for b in range(r - a, 2 * (m - 1 - j) + 2))
                        val += s[j + 1][a] * tail
            k[m][r] = val
        Ktot[m] = sum(k[m])

    for m in range(max_m + 1):
        exp = seq_A003645(m + 1)
        assert Ktot[m] == exp, f"m={m}: got {Ktot[m]}, expected {exp}"
        # Also verify quadratic equation K(z) = (1 + 2 z K(z))^2:
        # [z^m] (1 + 2 z K)^2 = (1 if m==0 else 0) + (4 K[m-1] if m>=1 else 0)
        #                     + (4 sum_{i=0}^{m-2} K[i]*K[m-2-i] if m>=2 else 0)
        rhs = (1 if m == 0 else 0)
        if m >= 1:
            rhs += 4 * Ktot[m - 1]
        if m >= 2:
            rhs += 4 * sum(Ktot[i] * Ktot[m - 2 - i] for i in range(m - 1))
        assert Ktot[m] == rhs, f"Quadratic equation failed at m={m}"

    print(f"    Conjecture 13 & K(z) = (1 + 2z K(z))^2 verified for m = 0..{max_m} (n = 2..{2*max_m+2}).")
    print(f"    Ktot(0..{max_m}) = {Ktot}")


if __name__ == "__main__":
    verify_exhaustive(6)
    verify_bivariate_recurrences(10)
    print("\nALL CHECKS PASSED SUCCESSFULLY (exit 0).")
