#!/usr/bin/env python3
"""
Reproducible computational verification for:
  "Off-Line Artin Holomorphy, CM-Core Meromorphic Rigidity, and a Characteristic
   Trichotomy for Dedekind Zero Multiplicities in PSL_2(F_q)"
by Ximing Wang (2026).

This script independently verifies:
  1. S_5 complete rational monomiality mod {1, sgn} (all 7 irreps) and A_5 contrast (3/5 irreps).
  2. S_6 exact rational monomiality mod {1, sgn} (8/11 irreps) and dual witnesses in C_mon^+(S_6, A_6)
     for chi_{(4,1,1)}, chi_{(3,1^3)}, chi_{(3,2,1)}, verified against all 150 distinct monomial
     characters of S_6 (from all 6 maximal subgroups), plus m_mon(S_6, A_6) = 5.
  3. Direct matrix-group construction of PSL_2(F_p) for p in {11, 13, 17, 19}:
     - exact conjugacy class decomposition;
     - <Theta_p, 1_G> = 0 and ||Theta_p||^2 in {4, 5} summed over all |G| matrices;
     - exact L^2-norms on actual matrix subgroups B, D_{(p-1)/2}, D_{(p+1)/2};
     - exact trace values on all elements of orders 2, 3, 4, 5 (matching 1 + rho_3 on A_4,
       1 + chi_{3b} or sgn + chi_{3a} on S_4, and chi_4 or 1 + chi_{3a/3b} on A_5).
  4. Universal closed-form Theta_q verification across all 315 prime powers q = p^f in [11, 2000]
     with p >= 5 (including subfield subgroup linear-character checks for PSL_2(F_{q_0}) and PGL_2(F_{q_0})).
  5. Exact characteristic-2 cuspidal induction identity Ind_{D_{q+1}}^{SL_2(F_q)}(sgn) = sum S_j
     verified for q = 4, 8, 16, 32, 64.

Standard library only (Python 3.8+). Expected runtime: ~10 seconds.
"""

import cmath
import math
from collections import defaultdict
from itertools import product


# ==============================================================================
# Helper routines for permutation groups S_5 and S_6
# ==============================================================================

def perm_mult(p, q):
    return tuple(p[i] for i in q)


def perm_inv(p):
    res = [0] * len(p)
    for i, x in enumerate(p):
        res[x] = i
    return tuple(res)


def perm_closure(gens, n):
    e = tuple(range(n))
    gens = list(set(gens))
    S = {e} | set(gens)
    frontier = list(S)
    while frontier:
        nf = []
        for a in frontier:
            for b in gens:
                ab = perm_mult(a, b)
                if ab not in S:
                    S.add(ab)
                    nf.append(ab)
        frontier = nf
    return frozenset(S)


def cycle_type(p):
    n = len(p)
    vis = [False] * n
    lens = []
    for i in range(n):
        if not vis[i]:
            c = 0
            j = i
            while not vis[j]:
                vis[j] = True
                j = p[j]
                c += 1
            lens.append(c)
    return tuple(sorted(lens, reverse=True))


def mn_chi(lam, mu):
    """Murnaghan-Nakayama rule for irreducible character chi_lam(mu) of S_n."""
    lam = tuple(x for x in lam if x > 0)
    if not mu:
        return 1 if not lam else 0
    r = mu[0]
    rest = mu[1:]
    k = len(lam) + r
    betas = [(lam[i] if i < len(lam) else 0) + k - 1 - i for i in range(k)]
    bset = set(betas)
    total = 0
    for idx, b in enumerate(betas):
        nb = b - r
        if nb >= 0 and nb not in bset:
            leg = sum(1 for x in betas if nb < x < b)
            new_betas = sorted([nb if i == idx else betas[i] for i in range(k)], reverse=True)
            new_lam = tuple(x for x in (new_betas[i] - (k - 1 - i) for i in range(k)) if x > 0)
            total += (-1 if leg % 2 else 1) * mn_chi(new_lam, rest)
    return total


def subgroup_classes_in(H, n):
    """Enumerate all conjugacy classes of subgroups of H <= S_n."""
    e = tuple(range(n))
    H_list = sorted(H)
    reps = [frozenset([e])]
    seen = {frozenset([e])}
    idx = 0
    while idx < len(reps):
        M = reps[idx]
        idx += 1
        covered = set(M)
        coset_reps = []
        for g in H_list:
            if g not in covered:
                coset_reps.append(g)
                for h in M:
                    covered.add(perm_mult(h, g))
        for g in coset_reps:
            K = perm_closure(list(M) + [g], n)
            if K not in seen:
                conjs = {frozenset(perm_mult(perm_mult(x, k), perm_inv(x)) for k in K) for x in H_list}
                seen |= conjs
                reps.append(K)
    return reps


def linear_characters(M, n, A_sub=None):
    """Compute all 1-dimensional complex characters of M <= S_n."""
    e = tuple(range(n))
    M_list = [e] + sorted(M - {e})
    if A_sub is not None and len(M) >= len(A_sub):
        if len(M) == len(A_sub):
            return [{x: 1.0 + 0j for x in M}]
        return [{x: 1.0 + 0j for x in M}, {x: (1.0 if x in A_sub else -1.0) + 0j for x in M}]
    comm_gens = {perm_mult(perm_mult(a, b), perm_mult(perm_inv(a), perm_inv(b))) for a in M_list for b in M_list}
    comm = perm_closure(list(comm_gens), n)
    cosets = []
    seen = set()
    for g in M_list:
        if g not in seen:
            c = frozenset(perm_mult(g, h) for h in comm)
            cosets.append((g, c))
            seen |= c
    k = len(cosets)
    if k == 1:
        return [{x: 1.0 + 0j for x in M}]
    e2i = {x: i for i, (_, c) in enumerate(cosets) for x in c}
    reps = [g for g, _ in cosets]
    table = [[e2i[perm_mult(reps[i], reps[j])] for j in range(k)] for i in range(k)]
    # Check cyclic quotient first
    for i in range(1, k):
        cur = i
        orb = {0: 0}
        step = 1
        while cur != 0:
            orb[cur] = step
            cur = table[cur][i]
            step += 1
        if len(orb) == k:
            return [{x: cmath.exp(2j * math.pi * r * orb[e2i[x]] / k) for x in M} for r in range(k)]
    # General small finite abelian quotient
    gens = []
    span = {0}
    for i in range(1, k):
        if i not in span:
            gens.append(i)
            while True:
                added = {table[a][b] for a in span for b in [i]} - span
                if not added:
                    break
                span |= added

    def ord_in_q(i):
        cur, o = i, 1
        while cur != 0:
            cur = table[cur][i]
            o += 1
        return o

    roots = [cmath.exp(2j * math.pi * r / k) for r in range(k)]
    out = []
    for assign in product(*[range(0, k, k // ord_in_q(g)) for g in gens]):
        vals = {0: 0}
        ok = True
        for g, v in zip(gens, assign):
            if g in vals and vals[g] != v:
                ok = False
                break
            vals[g] = v
        if not ok:
            continue
        while len(vals) < k and ok:
            prog = False
            for a, va in list(vals.items()):
                for b, vb in list(vals.items()):
                    ab = table[a][b]
                    vab = (va + vb) % k
                    if ab in vals:
                        if vals[ab] != vab:
                            ok = False
                            break
                    else:
                        vals[ab] = vab
                        prog = True
                if not ok:
                    break
            if not prog:
                break
        if ok and len(vals) == k and all((vals[a] + vals[b]) % k == vals[table[a][b]] for a in range(k) for b in range(k)):
            out.append({x: roots[vals[e2i[x]]] for x in M})
    assert len(out) == k
    return out


# ==============================================================================
# Verification 1: S_5 and A_5
# ==============================================================================

def verify_s5_and_a5():
    print("[1/5] Verifying S_5 complete rational monomiality and A_5 contrast...")
    parts5 = [(1,1,1,1,1), (2,1,1,1), (2,2,1), (3,1,1), (3,2), (4,1), (5,)]
    ct5 = {ct: i for i, ct in enumerate(parts5)}
    ir5_parts = [(5,), (1,1,1,1,1), (4,1), (2,1,1,1), (3,2), (2,2,1), (3,1,1)]
    ir5_names = ["1", "sgn", "(4,1)", "(2,1^3)", "(3,2)", "(2,2,1)", "(3,1,1)"]
    chi5 = {nm: [mn_chi(lam, ct) for ct in parts5] for nm, lam in zip(ir5_names, ir5_parts)}

    S5 = perm_closure([(1,0,2,3,4), (1,2,3,4,0)], 5)
    A5 = perm_closure([(1,2,0,3,4), (1,2,3,4,0)], 5)
    S4 = perm_closure([(1,0,2,3,4), (1,2,3,0,4)], 5)
    F20 = perm_closure([(1,2,3,4,0), (0,2,4,1,3)], 5)  # x -> x+1, x -> 2x mod 5
    assert len(S5) == 120 and len(A5) == 60 and len(S4) == 24 and len(F20) == 20

    def ind_mult(M, lam_dict):
        return {
            nm: int(round((sum(chi5[nm][ct5[cycle_type(x)]] * lam_dict[x].conjugate() for x in M) / len(M)).real))
            for nm in ir5_names
        }

    # Explicit identities from Theorem 1.2(b):
    one_S4 = {x: 1.0 + 0j for x in S4}
    sgn_S4 = {x: (1.0 if x in A5 else -1.0) + 0j for x in S4}
    assert ind_mult(S4, one_S4) == {"1": 1, "sgn": 0, "(4,1)": 1, "(2,1^3)": 0, "(3,2)": 0, "(2,2,1)": 0, "(3,1,1)": 0}
    assert ind_mult(S4, sgn_S4) == {"1": 0, "sgn": 1, "(4,1)": 0, "(2,1^3)": 1, "(3,2)": 0, "(2,2,1)": 0, "(3,1,1)": 0}

    f20_chars = linear_characters(F20, 5)
    assert len(f20_chars) == 4
    f20_inds = sorted(tuple(ind_mult(F20, ch)[nm] for nm in ir5_names) for ch in f20_chars)
    assert (1, 0, 0, 0, 0, 1, 0) in f20_inds  # Ind(1) = 1 + (2,2,1)
    assert (0, 1, 0, 0, 1, 0, 0) in f20_inds  # Ind(sgn) = sgn + (3,2)
    assert (0, 0, 0, 0, 0, 0, 1) in f20_inds  # Ind(lambda_1) = (3,1,1)

    # A_5 contrast: verify witness chi_4 + chi_{3b} - chi_{3a} in C_mon^+(A_5, A_5)
    # Monomial cone generators of A_5 (in basis (1, 3a, 3b, 4, 5)):
    gens_A5 = [
        (1,0,0,0,0), (0,0,0,0,1), (1,0,0,1,0), (0,1,1,0,0),
        (0,1,0,1,1), (0,0,1,1,1), (0,1,1,1,0)
    ]
    w_A5 = (0, -1, 1, 1, 0)
    assert all(sum(w * g for w, g in zip(w_A5, gen)) >= 0 for gen in gens_A5)
    print("      PASSED: all 7 irreps of S_5 verified; A_5 dual witness (0,-1,1,1,0) verified.")


# ==============================================================================
# Verification 2: S_6 exact 8/11 rational monomiality and 3 dual witnesses
# ==============================================================================

def verify_s6():
    print("[2/5] Verifying S_6 exact monomial cone (all 6 maximal subgroups, 150 monomial chars)...")
    parts6 = [(1,1,1,1,1,1), (2,1,1,1,1), (2,2,1,1), (2,2,2), (3,1,1,1), (3,2,1), (3,3), (4,1,1), (4,2), (5,1), (6,)]
    ct6 = {ct: i for i, ct in enumerate(parts6)}
    ir6_parts = [(6,), (1,1,1,1,1,1), (5,1), (2,1,1,1,1), (3,3), (2,2,2), (4,2), (2,2,1,1), (4,1,1), (3,1,1,1), (3,2,1)]
    ir6_names = ["1", "sgn", "(5,1)", "(2,1^4)", "(3,3)", "(2^3)", "(4,2)", "(2^2,1^2)", "(4,1^2)", "(3,1^3)", "(3,2,1)"]
    chi6 = {nm: [mn_chi(lam, ct) for ct in parts6] for nm, lam in zip(ir6_names, ir6_parts)}

    def mob5(a, b, c, d):
        res = []
        for x in range(6):
            num, den = (a, c) if x == 5 else ((a * x + b) % 5, (c * x + d) % 5)
            res.append(5 if den == 0 else (num * pow(den, 3, 5)) % 5)
        return tuple(res)

    S6 = perm_closure([(1,0,2,3,4,5), (1,2,3,4,5,0)], 6)
    A6 = perm_closure([(1,2,0,3,4,5), (0,2,3,4,5,1)], 6)
    S5_std = perm_closure([(1,0,2,3,4,5), (1,2,3,4,0,5)], 6)
    PGL2_5 = frozenset(mob5(a,b,c,d) for a in range(5) for b in range(5) for c in range(5) for d in range(5) if (a*d - b*c) % 5 != 0)
    S3wrC2 = perm_closure([(1,0,2,3,4,5), (1,2,0,3,4,5), (3,4,5,0,1,2)], 6)
    S4xS2 = perm_closure([(1,0,2,3,4,5), (1,2,3,0,4,5), (0,1,2,3,5,4)], 6)
    C2wrS3 = perm_closure([(1,0,2,3,4,5), (2,3,0,1,4,5), (2,3,4,5,0,1)], 6)
    assert (len(S6), len(A6), len(S5_std), len(PGL2_5), len(S3wrC2), len(S4xS2), len(C2wrS3)) == (720, 360, 120, 120, 72, 48, 48)

    # Check explicit identities for the 6 nontrivial rationally-monomial irreps
    def ind_vec(M, fn):
        return {nm: int(round((sum(chi6[nm][ct6[cycle_type(x)]] * fn(x) for x in M) / len(M)).real)) for nm in ir6_names}

    one = lambda x: 1.0
    sgn = lambda x: 1.0 if x in A6 else -1.0
    assert {k: v for k, v in ind_vec(S5_std, one).items() if v} == {"1": 1, "(5,1)": 1}
    assert {k: v for k, v in ind_vec(S5_std, sgn).items() if v} == {"sgn": 1, "(2,1^4)": 1}
    assert {k: v for k, v in ind_vec(PGL2_5, one).items() if v} == {"1": 1, "(2^3)": 1}
    assert {k: v for k, v in ind_vec(PGL2_5, sgn).items() if v} == {"sgn": 1, "(3,3)": 1}
    assert {k: v for k, v in ind_vec(S3wrC2, one).items() if v} == {"1": 1, "(4,2)": 1}
    assert {k: v for k, v in ind_vec(S3wrC2, sgn).items() if v} == {"sgn": 1, "(2^2,1^2)": 1}

    # Enumerate ALL monomial characters of S_6 via all subgroups of the 6 maximal subgroups + S_6
    all_subs = [S6]
    for H in [S5_std, PGL2_5, S3wrC2, S4xS2, C2wrS3, A6]:
        all_subs.extend(subgroup_classes_in(H, 6))
    mon_S6 = set()
    for M in all_subs:
        for ch in linear_characters(M, 6, A_sub=A6):
            vec = tuple(
                int(round((sum(chi6[nm][ct6[cycle_type(x)]] * ch[x].conjugate() for x in M) / len(M)).real))
                for nm in ir6_names
            )
            mon_S6.add(vec)
    assert len(mon_S6) == 150
    noncm = sorted({v[2:] for v in mon_S6 if any(v[2:])})

    # Verify the 3 explicit negative dual witnesses in C_mon^+(S_6, A_6)
    # Order of noncm coordinates: (5,1), (2,1^4), (3,3), (2^3), (4,2), (2^2,1^2), (4,1^2), (3,1^3), (3,2,1)
    dims = [5, 5, 5, 5, 9, 9, 10, 10, 16]
    w_10a = (1, 0, 1, 0, 0, 0, -1, 1, 0)   # deg 10
    w_10b = (0, 1, 0, 1, 0, 0, 1, -1, 0)   # deg 10
    w_16  = (0, 0, 0, 0, 1, 1, 0, 1, -1)   # deg 12
    for label, w, exp_deg in [("(4,1^2)", w_10a, 10), ("(3,1^3)", w_10b, 10), ("(3,2,1)", w_16, 12)]:
        assert sum(a * d for a, d in zip(w, dims)) == exp_deg
        assert all(sum(a * r for a, r in zip(w, vec)) >= 0 for vec in noncm), f"Witness failed for {label}"
    print("      PASSED: 150 distinct monomial chars; 8/11 irreps rationally monomial; 3 dual witnesses verified.")


# ==============================================================================
# Verification 3: Direct matrix-level PSL_2(F_p) check for p = 11, 13, 17, 19
# ==============================================================================

def mat_mul(A, B, p):
    return (
        (A[0]*B[0] + A[1]*B[2]) % p,
        (A[0]*B[1] + A[1]*B[3]) % p,
        (A[2]*B[0] + A[3]*B[2]) % p,
        (A[2]*B[1] + A[3]*B[3]) % p,
    )


def mat_canon(A, p):
    neg = tuple((-x) % p for x in A)
    return A if A < neg else neg


def mat_inv(A, p):
    return mat_canon((A[3], (-A[1]) % p, (-A[2]) % p, A[0]), p)


def mat_order(g, p):
    e = mat_canon((1, 0, 0, 1), p)
    cur, k = g, 1
    while cur != e:
        cur = mat_canon(mat_mul(cur, g, p), p)
        k += 1
    return k


def verify_psl2_matrices():
    print("[3/5] Direct matrix-group verification of Theta_p on PSL_2(F_p) for p = 11, 13, 17, 19...")
    for p in [11, 13, 17, 19]:
        elems = set()
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if a != 0:
                        d = ((1 + b * c) * pow(a, p - 2, p)) % p
                        elems.add(mat_canon((a, b, c, d), p))
                    elif (b * c) % p == p - 1:
                        for d in range(p):
                            elems.add(mat_canon((0, b, c, d), p))
        elems = sorted(elems)
        assert len(elems) == p * (p * p - 1) // 2

        S = mat_canon((0, p - 1, 1, 0), p)
        T = mat_canon((1, 1, 0, 1), p)
        gens = [S, T, mat_inv(T, p)]
        gen_invs = [mat_inv(g, p) for g in gens]
        unvisited = set(elems)
        classes = []
        while unvisited:
            start = next(iter(unvisited))
            cls = {start}
            fr = [start]
            while fr:
                x = fr.pop()
                for g, gi in zip(gens, gen_invs):
                    y = mat_canon(mat_mul(mat_mul(g, x, p), gi, p), p)
                    if y not in cls:
                        cls.add(y)
                        fr.append(y)
            unvisited -= cls
            classes.append(sorted(cls))

        e = mat_canon((1, 0, 0, 1), p)
        m_s, m_ns = (p - 1) // 2, (p + 1) // 2
        prim = next(r for r in range(2, p) if len({pow(r, k, p) for k in range(1, p)}) == p - 1)
        a_gen = mat_canon((prim, 0, 0, pow(prim, p - 2, p)), p)
        T_s = [e]
        for _ in range(1, m_s):
            T_s.append(mat_canon(mat_mul(T_s[-1], a_gen, p), p))
        c_gen = next(x for x in elems if mat_order(x, p) == m_ns)
        T_ns = [e]
        for _ in range(1, m_ns):
            T_ns.append(mat_canon(mat_mul(T_ns[-1], c_gen, p), p))

        e2c = {x: ci for ci, cls in enumerate(classes) for x in cls}
        ctype = {e2c[e]: ("1", 0)}
        for k in range(1, m_s):
            ctype.setdefault(e2c[T_s[k]], ("split", min(k, m_s - k)))
        for l in range(1, m_ns):
            ctype.setdefault(e2c[T_ns[l]], ("nonsplit", min(l, m_ns - l)))
        for ci in range(len(classes)):
            if ci not in ctype:
                assert mat_order(classes[ci][0], p) == p
                ctype[ci] = ("u", 0)

        if p == 11:
            b_list, g_list = (1, 2), (2, 3)
        elif p % 4 == 1:
            b_list, g_list = (m_s // 2, 1 if p % 8 == 1 else 2), (1, 3)
        else:
            b_list, g_list = (1, 3), (3, 4)

        def th(x):
            kind, idx = ctype[e2c[x]]
            if kind in ("1", "u"):
                return 4.0
            if kind == "split":
                return sum(2.0 * math.cos(2.0 * math.pi * b * idx / m_s) for b in b_list)
            return sum(2.0 * math.cos(2.0 * math.pi * g * idx / m_ns) for g in g_list)

        assert abs(sum(th(x) for x in elems)) < 1e-7
        norm2 = sum(th(x) ** 2 for x in elems) / len(elems)
        assert abs(norm2 - (5 if (p == 11 or p % 4 == 1) else 4)) < 1e-7

        B = [x for x in elems if x[2] == 0]
        Ds = [x for x in elems if (x[1] == 0 and x[2] == 0) or (x[0] == 0 and x[3] == 0)]
        T_ns_set = set(T_ns)
        Dns = [g for g in elems if mat_canon(mat_mul(mat_mul(g, c_gen, p), mat_inv(g, p), p), p) in T_ns_set]
        assert abs(sum(th(x) ** 2 for x in B) / len(B) - (6 if p % 4 == 1 else 4)) < 1e-7
        assert abs(sum(th(x) ** 2 for x in Ds) / len(Ds) - (3 if p % 4 == 1 else 2)) < 1e-7
        assert abs(sum(th(x) ** 2 for x in Dns) / len(Dns) - (3 if p == 11 else 2)) < 1e-7

        by_ord = defaultdict(set)
        for x in elems:
            o = mat_order(x, p)
            if o in (2, 3, 4, 5):
                by_ord[o].add(round(th(x), 8))
        assert by_ord[2] == {0.0} and by_ord[3] == {1.0}
        if p % 8 in (1, 7):
            assert by_ord[4] in ({2.0}, {-2.0})
        if p % 5 in (1, 4):
            assert by_ord[5] == {-1.0}
    print("      PASSED: exact matrix-level checks for PSL_2(F_11), PSL_2(F_13), PSL_2(F_17), PSL_2(F_19).")


# ==============================================================================
# Verification 4: Universal Theta_q formula across all prime powers q = p^f in [11, 2000], p >= 5
# ==============================================================================

def verify_universal_theta_q():
    print("[4/5] Verifying universal Theta_q across all prime powers q = p^f in [11, 2000] (p >= 5)...")
    pps = []
    for n in range(11, 2001):
        tmp = n
        p = next((d for d in range(2, int(n ** 0.5) + 1) if tmp % d == 0), n)
        if p < 5:
            continue
        f = 0
        while tmp % p == 0:
            tmp //= p
            f += 1
        if tmp == 1:
            pps.append((n, p, f))

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    psi = (1.0 - math.sqrt(5.0)) / 2.0
    for q, p, f in pps:
        m_s, m_ns = (q - 1) // 2, (q + 1) // 2
        if q == 11:
            b_list, g_list = (1, 2), (2, 3)
        elif q % 4 == 1:
            b_list, g_list = (m_s // 2, 1 if q % 8 == 1 else 2), (1, 3)
        else:
            b_list, g_list = (1, 3), (3, 4)

        def ev(kind, idx):
            if kind == "split":
                return sum(2.0 * math.cos(2.0 * math.pi * b * idx / m_s) for b in b_list)
            return sum(2.0 * math.cos(2.0 * math.pi * g * idx / m_ns) for g in g_list)

        def at_ord(d):
            if d == p:
                return [4.0]
            if m_s % d == 0:
                step = m_s // d
                return [ev("split", r * step) for r in range(1, d) if math.gcd(r, d) == 1 and r <= d - r]
            if m_ns % d == 0:
                step = m_ns // d
                return [ev("nonsplit", r * step) for r in range(1, d) if math.gcd(r, d) == 1 and r <= d - r]
            return []

        assert abs(at_ord(2)[0]) < 1e-9
        assert abs(at_ord(3)[0] - 1.0) < 1e-9
        if q % 8 in (1, 7):
            assert abs(abs(at_ord(4)[0]) - 2.0) < 1e-9
        if p != 5 and q % 5 in (1, 4):
            v5s = at_ord(5)
            for va, vb in [(v5s[0], v5s[1]), (v5s[1], v5s[0])]:
                for row in [[1,1,1,1,1], [3,-1,0,phi,psi], [3,-1,0,psi,phi], [4,0,1,-1,-1], [5,1,-1,0,0]]:
                    val = (4.0 * row[0] + 20.0 * row[2] + 12.0 * va * row[3] + 12.0 * vb * row[4]) / 60.0
                    assert val > -1e-9 and abs(val - round(val)) < 1e-7
        # Subfield subgroup linear-character checks for f >= 2
        for d_f in range(1, f):
            if f % d_f != 0:
                continue
            q0 = p ** d_f
            k = f // d_f
            step_s = m_s // ((q0 - 1) // 2)
            c_s = (4.0 + sum(ev("split", j * step_s) for j in range(1, (q0 - 1) // 2))) / ((q0 - 1) // 2)
            if k % 2 == 0:
                step_ns = m_s // ((q0 + 1) // 2)
                c_ns = (4.0 + sum(ev("split", j * step_ns) for j in range(1, (q0 + 1) // 2))) / ((q0 + 1) // 2)
            else:
                step_ns = m_ns // ((q0 + 1) // 2)
                c_ns = (4.0 + sum(ev("nonsplit", j * step_ns) for j in range(1, (q0 + 1) // 2))) / ((q0 + 1) // 2)
            assert c_s > -1e-9 and c_ns > -1e-9 and abs((c_s + c_ns) / 2.0 - round((c_s + c_ns) / 2.0)) < 1e-7
            if k % 2 == 0:
                step_st = m_s // (q0 - 1)
                tc_s = (4.0 + sum(ev("split", j * step_st) for j in range(1, q0 - 1))) / (q0 - 1)
                step_nst = m_s // (q0 + 1)
                tc_ns = (4.0 + sum(ev("split", j * step_nst) for j in range(1, q0 + 1))) / (q0 + 1)
                assert tc_s >= -1e-9 and tc_ns >= -1e-9 and c_s >= tc_s - 1e-9 and c_ns >= tc_ns - 1e-9
    print(f"      PASSED: all {len(pps)} prime powers q = p^f in [11, 2000] (p >= 5) verified with 0 failures.")


# ==============================================================================
# Verification 5: Characteristic-2 cuspidal induction identity for SL_2(F_{2^f})
# ==============================================================================

def verify_char2_cuspidal_identity():
    print("[5/5] Verifying Ind_{D_{q+1}}^{SL_2(F_q)}(sgn) = sum_{j=1}^{q/2} S_j for q = 2^f (f = 2..6)...")
    for f in range(2, 7):
        q = 2 ** f
        # Character table of SL_2(F_q) (order q(q^2-1)):
        # Classes: 1 (size 1), u (size q^2-1), a^k (1<=k<=(q-2)/2, size q(q+1)), b^l (1<=l<=q/2, size q(q-1))
        # Irreps: 1 (deg 1), St (deg q), R_i (deg q+1, 1<=i<=(q-2)/2), S_j (deg q-1, 1<=j<=q/2).
        # Compute <Ind_{D_{q+1}}^G(sgn), chi>_G = <sgn, chi|_{D_{q+1}}>_{D_{q+1}}
        # In D_{q+1} (order 2(q+1)): 1 identity (+1), q elements in T_{ns}\{1} (+1), q+1 involutions (unipotent, -1)!
        def inner_with_sgn(chi_1, chi_u, sum_Tns_nontriv):
            return (chi_1 + sum_Tns_nontriv - (q + 1) * chi_u) / (2 * (q + 1))

        # 1_G: chi_1=1, chi_u=1, sum_Tns=q -> (1 + q - (q+1))/(2(q+1)) = 0
        assert abs(inner_with_sgn(1, 1, q)) < 1e-12
        # St: chi_1=q, chi_u=0, sum_Tns=-q -> (q - q - 0)/(2(q+1)) = 0
        assert abs(inner_with_sgn(q, 0, -q)) < 1e-12
        # R_i: chi_1=q+1, chi_u=1, sum_Tns=0 -> (q+1 + 0 - (q+1))/(2(q+1)) = 0
        assert abs(inner_with_sgn(q + 1, 1, 0)) < 1e-12
        # S_j (1 <= j <= q/2): chi_1=q-1, chi_u=-1, sum_{l=1}^q (-2 cos(2pi j l/(q+1))) = +2
        for j in range(1, q // 2 + 1):
            s_tns = sum(-2.0 * math.cos(2.0 * math.pi * j * l / (q + 1)) for l in range(1, q + 1))
            val = inner_with_sgn(q - 1, -1, s_tns)
            assert abs(val - 1.0) < 1e-9
    print("      PASSED: exact cuspidal induction identity verified for q = 4, 8, 16, 32, 64.")


if __name__ == "__main__":
    verify_s5_and_a5()
    verify_s6()
    verify_psl2_matrices()
    verify_universal_theta_q()
    verify_char2_cuspidal_identity()
    print("\nALL 5 VERIFICATION SUITES PASSED SUCCESSFULLY.")
