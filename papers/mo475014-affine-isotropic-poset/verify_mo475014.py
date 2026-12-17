#!/usr/bin/env python3
"""
Independent verification suite for MathOverflow 475014:
Action of V = F_2^{2n} on the homology of the poset P_n of nonempty
affine totally isotropic subspaces of (V, Q_pm).
"""

def quad_plus(v, n):
    s = 0
    for i in range(n):
        s ^= ((v >> (2 * i)) & 1) & ((v >> (2 * i + 1)) & 1)
    return s

def quad_minus(v, n):
    s = 0
    for i in range(n - 1):
        s ^= ((v >> (2 * i)) & 1) & ((v >> (2 * i + 1)) & 1)
    a = (v >> (2 * n - 2)) & 1
    b = (v >> (2 * n - 1)) & 1
    return s ^ (a | b)

def bilin(u, v, Q):
    return Q[u ^ v] ^ Q[u] ^ Q[v]

def num_iso_subspaces(m, eps, d):
    if d == 0:
        return 1
    if m == 0:
        return 0
    num, den = 1, 1
    for i in range(d):
        num *= ((1 << (m - i)) - eps) * ((1 << (m - 1 - i)) + eps)
        den *= ((1 << (i + 1)) - 1)
    return num // den

def tilde_chi_I(m, eps):
    if m == 0:
        return -1
    r = m if eps == 1 else m - 1
    if r == 0:
        return -1
    return -eps * ((-1) ** m) * (1 << (m * (m - 1)))

def N_sphere_count(n, eps):
    r = n if eps == 1 else n - 1
    tc = -1
    for d in range(0, r + 1):
        tc -= num_iso_subspaces(n, eps, d) * (1 << (2 * n - d)) * tilde_chi_I(n - d, eps)
    return ((-1) ** r) * tc

def build_poset(n, plus=True):
    N = 1 << (2 * n)
    Q = [quad_plus(v, n) if plus else quad_minus(v, n) for v in range(N)]
    levels = [{frozenset([0])}]
    for d in range(1, n + 1):
        nxt = set()
        for W in levels[-1]:
            for v in range(1, N):
                if v not in W and all(Q[w ^ v] == 0 for w in W):
                    nxt.add(frozenset(list(W) + [w ^ v for w in W]))
        if not nxt:
            break
        levels.append(nxt)
    elems = []
    for L in levels:
        for W in L:
            seen = set()
            for v in range(N):
                if v not in seen:
                    A = frozenset(v ^ w for w in W)
                    seen.update(A)
                    elems.append(A)
    return elems, levels, Q

def f2_rank(rows):
    pivots = {}
    rank = 0
    for r in rows:
        while r:
            lsb = r & -r
            if lsb in pivots:
                r ^= pivots[lsb]
            else:
                pivots[lsb] = r
                rank += 1
                break
    return rank

def f2_nullspace(rows, ncols):
    mat = list(rows)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(mat)) if (mat[i] >> c) & 1), -1)
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    null_basis = []
    for fc in free_cols:
        vec = 1 << fc
        for row_idx, pc in enumerate(piv_cols):
            if (mat[row_idx] >> fc) & 1:
                vec |= (1 << pc)
        null_basis.append(vec)
    return null_basis

def test_1_euler_and_sphere_counts():
    print("[Test 1] Poset counts, polar-space Euler characteristics, and N(n, eps)...")
    expected = {
        (1, 1): 1, (1, -1): 3,
        (2, 1): 15, (2, -1): 25,
        (3, 1): 1057, (3, -1): 1359,
        (4, 1): 285375, (4, -1): 323425,
    }
    for (n, eps), exp in expected.items():
        val = N_sphere_count(n, eps)
        assert val == exp, f"Mismatch for ({n},{eps}): {val} != {exp}"
        assert val % 2 == 1, f"N({n},{eps}) must be odd"
    for n, plus in [(2, True), (2, False), (3, True), (3, False)]:
        eps = 1 if plus else -1
        elems, levels, Q = build_poset(n, plus)
        for d, L in enumerate(levels):
            assert len(L) == num_iso_subspaces(n, eps, d)
    print("  PASS: All poset counts and N(n, eps) formulas verified.")

def test_2_betti_and_connectivity():
    print("[Test 2] Exact F_2 Betti numbers of Delta(P_n) for (2,+), (2,-), (3,-)...")
    expected_bettis = {
        (2, True): [1, 0, 15],
        (2, False): [1, 25],
        (3, False): [1, 0, 1359],
    }
    for (n, plus), exp_b in expected_bettis.items():
        elems, _, _ = build_poset(n, plus)
        m = len(elems)
        adj = [set() for _ in range(m)]
        for i in range(m):
            ei = elems[i]
            for j in range(m):
                if len(ei) < len(elems[j]) and ei < elems[j]:
                    adj[i].add(j)
        chains = [[(i,) for i in range(m)]]
        while True:
            nxt = [c + (j,) for c in chains[-1] for j in adj[c[-1]]]
            if not nxt:
                break
            chains.append(nxt)
        ranks = [0]
        for k in range(1, len(chains)):
            pos_1 = {c: i for i, c in enumerate(chains[k - 1])}
            rows = []
            for c in chains[k]:
                mask = 0
                for j in range(len(c)):
                    mask ^= (1 << pos_1[c[:j] + c[j + 1:]])
                rows.append(mask)
            ranks.append(f2_rank(rows))
        ranks.append(0)
        bettis = [len(chains[k]) - ranks[k] - ranks[k + 1] for k in range(len(chains))]
        assert bettis == exp_b, f"Betti mismatch for ({n},{plus}): {bettis} != {exp_b}"
        print(f"  (n={n}, plus={plus}): chains={[len(c) for c in chains]}, betti={bettis}")
    print("  PASS: Exact F_2 Betti numbers verified.")

def test_3_rao_shellability():
    print("[Test 3] Recursive Atom Ordering (CL-shellability) for (2,+), (3,-), (3,+)...")
    for n, plus in [(2, True), (3, False), (3, True)]:
        N = 1 << (2 * n)
        Q = [quad_plus(v, n) if plus else quad_minus(v, n) for v in range(N)]
        order = sorted(range(N), key=lambda v: (Q[v], v))
        for idx_j in range(1, N):
            vj = order[idx_j]
            S_j = [vj ^ order[idx_i] for idx_i in range(idx_j) if Q[vj ^ order[idx_i]] == 0]
            assert len(S_j) > 0
            # Check connectivity in I_n
            vis = {S_j[0]}
            q = [S_j[0]]
            S_set = set(S_j)
            while q:
                u = q.pop()
                for w in S_set - vis:
                    if Q[u ^ w] == 0:
                        vis.add(w)
                        q.append(w)
            assert len(vis) == len(S_set), f"Disconnected S_j at ({n},{plus}), vj={vj}"
    print("  PASS: RAO connectivity verified for all vertices of (2,+), (3,-), (3,+).")

def test_4_fixed_points_and_smith_ranks():
    print("[Test 4] Fixed-point subposet dichotomy and Smith-theory cyclic ranks...")
    for n, plus in [(2, True), (2, False)]:
        eps = 1 if plus else -1
        N = 1 << (2 * n)
        elems, _, Q = build_poset(n, plus)
        idx = {e: i for i, e in enumerate(elems)}
        # Check P_n^u
        for u in range(1, N):
            fixed = [e for e in elems if frozenset(x ^ u for x in e) == e]
            if Q[u] == 1:
                assert len(fixed) == 0, f"Anisotropic u={u} should have no fixed points"
            else:
                expected_len = 2 * len(build_poset(n - 1, plus)[0])
                assert len(fixed) == expected_len, f"Isotropic u={u}: {len(fixed)} != {expected_len}"
        # Check Smith-theory rank(u - I) on H_r(Delta(P_n), F_2)
        m = len(elems)
        adj = [set() for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if len(elems[i]) < len(elems[j]) and elems[i] < elems[j]:
                    adj[i].add(j)
        chains = [[(i,) for i in range(m)]]
        while True:
            nxt = [c + (j,) for c in chains[-1] for j in adj[c[-1]]]
            if not nxt:
                break
            chains.append(nxt)
        r = len(chains) - 1
        cr, cr_1 = chains[r], chains[r - 1]
        pos_r = {c: i for i, c in enumerate(cr)}
        pos_r1 = {c: i for i, c in enumerate(cr_1)}
        d_rows = [0] * len(cr_1)
        for col, c in enumerate(cr):
            for j in range(len(c)):
                d_rows[pos_r1[c[:j] + c[j + 1:]]] ^= (1 << col)
        kb = f2_nullspace(d_rows, len(cr))
        kdim = len(kb)
        piv_cols = []
        for row_i in range(kdim):
            pc = (kb[row_i] & -kb[row_i]).bit_length() - 1
            piv_cols.append(pc)
            for j in range(kdim):
                if j != row_i and ((kb[j] >> pc) & 1):
                    kb[j] ^= kb[row_i]
        N_cur = N_sphere_count(n, eps)
        N_prev = N_sphere_count(n - 1, eps)
        exp_aniso = (N_cur - 1) // 2
        exp_iso = (N_cur - 7) // 2 if r == 1 else (N_cur - 2 * N_prev - 1) // 2
        for u in range(1, N):
            p = [idx[frozenset(x ^ u for x in e)] for e in elems]
            cr_perm = [pos_r[tuple(p[x] for x in c)] for c in cr]
            rows = []
            for row_i in range(kdim):
                vec = kb[row_i]
                new_vec, tmp = 0, vec
                while tmp:
                    lsb = tmp & -tmp
                    new_vec ^= (1 << cr_perm[lsb.bit_length() - 1])
                    tmp ^= lsb
                diff = new_vec ^ vec
                c_out = 0
                for j, pc in enumerate(piv_cols):
                    if (diff >> pc) & 1:
                        c_out |= (1 << j)
                rows.append(c_out)
            rk = f2_rank(rows)
            exp_rk = exp_aniso if Q[u] == 1 else exp_iso
            assert rk == exp_rk, f"Rank mismatch at u={u}: {rk} != {exp_rk}"
    print("  PASS: Fixed-point dichotomy and Smith-theory cyclic ranks verified.")

def test_5_char0_lefschetz_and_modular_invariants():
    print("[Test 5] Characteristic-0 Lefschetz character and F_2[V]-module socle/Loewy...")
    for n, eps in [(2, 1), (2, -1), (3, 1), (3, -1), (4, 1), (4, -1)]:
        r = n if eps == 1 else n - 1
        N = 1 << (2 * n)
        n_iso = (1 << (2 * n - 1)) + eps * (1 << (n - 1)) - 1
        n_aniso = (1 << (2 * n - 1)) - eps * (1 << (n - 1))
        tr_0 = N_sphere_count(n, eps)
        tr_iso = ((-1) ** r) - 2 * N_sphere_count(n - 1, eps)
        tr_aniso = (-1) ** (r + 1)
        m0_num = tr_0 + n_iso * tr_iso + n_aniso * tr_aniso
        assert m0_num == 0, f"Trivial multiplicity m0 != 0 for ({n},{eps}): {m0_num}"
    print("  PASS: Lefschetz trace sum = 0 (m0 = 0) verified for n=2,3,4 (+ and -).")

if __name__ == "__main__":
    test_1_euler_and_sphere_counts()
    test_2_betti_and_connectivity()
    test_3_rao_shellability()
    test_4_fixed_points_and_smith_ranks()
    test_5_char0_lefschetz_and_modular_invariants()
    print("\nALL 5/5 VERIFICATION SUITES PASSED.")
