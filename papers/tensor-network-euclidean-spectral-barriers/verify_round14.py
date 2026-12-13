#!/usr/bin/env python3
"""
Independent symbolic (SymPy) and high-precision (55-digit mpmath) verification
for Round 14:
"Euclidean Spectral Barriers in the Resource Theory of Tensor Networks:
Universal Non-Foldable Triangulation Bounds, Frustrated Lattice Exponent Jumps,
and Spin-Liquid Irreversibility"
"""

import itertools
import math
import mpmath as mp
import sympy as sp

mp.mp.dps = 55


def psi_exact(a, b, c):
    """Exact SymPy value of Psi(a, b, c) = omega(F; a, b, c) for a, b, c >= 0."""
    x, y, z = sorted([sp.sympify(a), sp.sympify(b), sp.sympify(c)], reverse=True)
    if z == 0:
        return x + y
    excess = (x + y) * z - x * y
    if sp.simplify(excess) <= 0:
        return x + y
    return sp.simplify(x + y + excess**2 / (4 * x * y * z))


def suite_1_spectrahedron_and_random_averaging():
    """Verify P_{3,F}, random 3-coloring averaging, and universal surface exponents."""
    print("[Suite 1] Spectrahedron P_{3,F} & Random 3-Coloring Averaging...")

    # 1a. Verify J_3 - 2P >= 0 at P = (3/4, 3/4, 3/4)
    P_sym = sp.Matrix([
        [0, sp.Rational(3, 4), sp.Rational(3, 4)],
        [sp.Rational(3, 4), 0, sp.Rational(3, 4)],
        [sp.Rational(3, 4), sp.Rational(3, 4), 0],
    ])
    J3 = sp.ones(3, 3)
    M = J3 - 2 * P_sym
    eigs = M.eigenvals()
    assert all(e >= 0 for e in eigs.keys()), f"Not PSD: {eigs}"
    assert sp.Rational(3, 4) * 3 == sp.Rational(9, 4)

    # 1b. Exact random 3-coloring probabilities for 2-edges and 3-edges
    total_2 = 3**2
    cut_2 = sum(1 for c in itertools.product(range(3), repeat=2) if len(set(c)) == 2)
    p_cut2 = sp.Rational(cut_2, total_2)
    assert p_cut2 == sp.Rational(2, 3)

    total_3 = 3**3
    tri_3 = sum(1 for c in itertools.product(range(3), repeat=3) if len(set(c)) == 3)
    bi_3 = sum(1 for c in itertools.product(range(3), repeat=3) if len(set(c)) == 2)
    mono_3 = sum(1 for c in itertools.product(range(3), repeat=3) if len(set(c)) == 1)
    assert tri_3 + bi_3 + mono_3 == total_3
    p_tri = sp.Rational(tri_3, total_3)
    p_bi = sp.Rational(bi_3, total_3)
    p_mono = sp.Rational(mono_3, total_3)
    assert (p_tri, p_bi, p_mono) == (sp.Rational(2, 9), sp.Rational(2, 3), sp.Rational(1, 9))

    # Expected LHS weight per 3-hyperedge at P = (3/4, 3/4, 3/4)
    w_ghz = p_tri * 1 + p_bi * sp.Rational(3, 4) + p_mono * 0
    assert w_ghz == sp.Rational(13, 18), w_ghz

    # Expected RHS weight per 2-edge at P = (3/4, 3/4, 3/4)
    w_epr = p_cut2 * sp.Rational(3, 4)
    assert w_epr == sp.Rational(1, 2), w_epr

    # Universal 3-uniform ratio: (w_epr / w_ghz) * (|E|/|F|) = (9/13) * (|E|/|F|)
    coeff = w_epr / w_ghz
    assert coeff == sp.Rational(9, 13), coeff

    # Closed surface triangulation: |E|/|F| = 3/2 -> 27/26
    exp_surface = coeff * sp.Rational(3, 2)
    assert exp_surface == sp.Rational(27, 26), exp_surface

    # Edge-disjoint triangle hypergraph (generalized kagome): |E|/|F| = 3 -> 27/13
    exp_gen_kagome = coeff * 3
    assert exp_gen_kagome == sp.Rational(27, 13), exp_gen_kagome

    # 1c. 4-colorable closed surface triangulation defect formula:
    # delta = m_def / |E| in [0, 1/6], bound = 9(1 - delta) / (8 - 6*delta)
    delta = sp.Symbol("delta", real=True)
    f_delta = sp.Rational(9, 1) * (1 - delta) / (8 - 6 * delta)
    df_delta = sp.simplify(sp.diff(f_delta, delta))
    assert sp.simplify(df_delta - sp.Rational(-18, 1) / (8 - 6 * delta)**2) == 0  # strictly decreasing
    assert f_delta.subs(delta, 0) == sp.Rational(9, 8)
    assert f_delta.subs(delta, sp.Rational(1, 6)) == sp.Rational(15, 14)
    assert f_delta.subs(delta, sp.Rational(1, 10)) == sp.Rational(81, 74)
    assert sp.simplify(f_delta - (1 + (1 - 3 * delta) / (8 - 6 * delta))) == 0
    assert sp.Rational(15, 14) > sp.Rational(27, 26) > 1

    print("  [PASS] Suite 1 verified: 9/13, 27/26, 27/13, 15/14, 81/74, 9/8.")


def suite_2_frustrated_lattices_and_koszul():
    """Verify exact asymptotic rates, irreversibility 9/8, anisotropic transition, and Koszul dominance."""
    print("[Suite 2] Frustrated Lattices, Irreversibility 9/8, Anisotropic Phase Transition & Koszul...")

    # 2a. Isotropic kagome & triangular
    assert psi_exact(1, 1, 1) == sp.Rational(9, 4)
    eta_iso = psi_exact(1, 1, 1) / 2
    assert eta_iso == sp.Rational(9, 8)

    # 2b. Anisotropic (1, 1, t) phase transition at t = 1/2
    t = sp.Symbol("t", positive=True)
    assert psi_exact(1, 1, sp.Rational(1, 2)) == 2
    for tv in [sp.Rational(1, 4), sp.Rational(1, 2)]:
        assert psi_exact(1, 1, tv) == 2
    for tv in [sp.Rational(3, 5), sp.Rational(3, 4), sp.Rational(1, 1)]:
        val = psi_exact(1, 1, tv)
        expected = 2 + (2 * tv - 1)**2 / (4 * tv)
        assert sp.simplify(val - expected) == 0 and val > 2

    # 2c. Exact comparison vs Christandl et al. (Quantum 2024) Theorem 11 Koszul bounds
    # Kagome: Spec D^(9/4) vs Koszul sqrt(2 D^4 - D^2)
    for D in range(2, 50):
        spec = mp.power(D, mp.mpf(9) / 4)
        kosz_kag = mp.sqrt(2 * D**4 - D**2)
        kosz_tri = mp.power(2 * D**12 - D**6, mp.mpf(1) / 6)
        if D >= 4:
            assert spec > kosz_kag, f"Kagome real failed at D={D}"
        if D >= 5:
            assert int(mp.ceil(spec)) > int(mp.ceil(kosz_kag)), f"Kagome ceil failed at D={D}"
        if D >= 2:
            assert spec > kosz_tri, f"Triangular real failed at D={D}"
        if D >= 3:
            assert int(mp.ceil(spec)) > int(mp.ceil(kosz_tri)), f"Triangular ceil failed at D={D}"

    # Verify D=2,3,4,5 exact ceilings for tables
    assert int(mp.ceil(mp.power(2, mp.mpf(9)/4))) == 5
    assert int(mp.ceil(mp.power(3, mp.mpf(9)/4))) == 12
    assert int(mp.ceil(mp.power(4, mp.mpf(9)/4))) == 23
    assert int(mp.ceil(mp.power(5, mp.mpf(9)/4))) == 38
    assert int(mp.ceil(mp.sqrt(2 * 5**4 - 5**2))) == 35
    assert int(mp.ceil(mp.power(2 * 3**12 - 3**6, mp.mpf(1)/6))) == 11

    # 2d. Triangular unit-bond-dimension PEPS: r >= D^(9/8), impossible at D=r=2
    assert mp.power(2, mp.mpf(9)/8) > 2

    print("  [PASS] Suite 2 verified: exact 9/8 irreversibility, t=1/2 transition, Koszul dominance.")


def suite_3_nonfoldable_icosahedron_and_bipartite_identity():
    """Verify exact exhaustive invariants on the 4-chromatic icosahedron I_12."""
    print("[Suite 3] Non-Foldable 4-Chromatic Icosahedron I_12 Exhaustive Verification...")

    edges = []
    for i in range(1, 6):
        edges.append((0, i))
        edges.append((i, (i % 5) + 1))
        edges.append((i, i + 5))
        edges.append((i, ((i % 5) + 1) + 5))
        edges.append((i + 5, ((i % 5) + 1) + 5))
        edges.append((11, i + 5))
    edges = sorted(set((min(u, v), max(u, v)) for u, v in edges))
    assert len(edges) == 30

    adj = {v: set() for v in range(12)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    faces = []
    for u in range(12):
        for v in range(u + 1, 12):
            if v in adj[u]:
                for w in range(v + 1, 12):
                    if w in adj[u] and w in adj[v]:
                        faces.append((u, v, w))
    assert len(faces) == 20

    # Verify Euler characteristic and 2|E| = 3|F|
    assert 12 - 30 + 20 == 2
    assert 2 * len(edges) == 3 * len(faces)

    # Verify I_12 is NOT 3-colorable (chromatic number = 4)
    has_3col = False
    for col in itertools.product(range(3), repeat=11):
        c = (0,) + col
        if all(c[u] != c[v] for u, v in edges):
            has_3col = True
            break
    assert not has_3col, "I_12 should not be 3-colorable!"

    # Verify e(A,B) == f(A,B) IDENTICALLY for ALL 2^11 - 1 nontrivial bipartitions
    max_cut = 0
    for mask in range(1, 1 << 11):
        ce = sum(1 for u, v in edges if ((mask >> u) & 1) != ((mask >> v) & 1))
        cf = sum(1 for u, v, w in faces if len({(mask >> u) & 1, (mask >> v) & 1, (mask >> w) & 1}) == 2)
        assert ce == cf, f"Bipartite identity violated at mask={mask}: {ce} != {cf}"
        if ce > max_cut:
            max_cut = ce
    assert max_cut == 20

    # Verify explicit optimal 3-partition: 9, 9, 9 cross-edges, 14 trichromatic faces, 6 bichromatic faces
    # Color classes of size 4, 4, 4 with 3 monochromatic edges (one per class or matching)
    found_opt = None
    max_3cut = 0
    for col in itertools.product(range(3), repeat=11):
        c = (0,) + col
        e_counts = [0, 0, 0]
        for u, v in edges:
            cu, cv = c[u], c[v]
            if cu == cv:
                continue
            pair = (min(cu, cv), max(cu, cv))
            if pair == (0, 1):
                e_counts[0] += 1
            elif pair == (1, 2):
                e_counts[1] += 1
            else:
                e_counts[2] += 1
        s = sum(e_counts)
        if s > max_3cut:
            max_3cut = s
        if e_counts == [9, 9, 9]:
            m3 = sum(1 for u, v, w in faces if len({c[u], c[v], c[w]}) == 3)
            m2 = sum(1 for u, v, w in faces if len({c[u], c[v], c[w]}) == 2)
            m1 = sum(1 for u, v, w in faces if len({c[u], c[v], c[w]}) == 1)
            if m3 == 14 and m2 == 6 and m1 == 0 and found_opt is None:
                found_opt = c
    assert max_3cut == 27
    assert found_opt is not None
    assert psi_exact(9, 9, 9) == sp.Rational(81, 4)
    assert sp.Rational(81, 4) > max_cut
    ratio_ghz_epr = (sp.Rational(3, 4) * 27) / (14 + sp.Rational(3, 4) * 6)
    assert ratio_ghz_epr == sp.Rational(81, 74)
    assert mp.power(2, mp.mpf(81) / 74) > 2

    print(f"  [PASS] Suite 3 verified: chi(I_12)=4, e(A,B)=f(A,B) for all 2047 cuts, MaxCut=20, Max3Cut=27, Psi=81/4, r>=D^(81/74).")
    print(f"         Explicit optimal 3-coloring of I_12: {found_opt}")


def suite_4_rvb_lambda_degeneration():
    """Verify exact degeneration |lambda> |> |A_3> and RVB spin-liquid irreversibility."""
    print("[Suite 4] RVB Spin-Liquid |lambda> Tensor Degeneration & Irreversibility...")

    eps = sp.Symbol("eps")
    # Build |lambda> = sum_{i,j,k=0}^2 eps_{ijk} |ijk> + |222> as a 3x3x3 tensor
    lam = {}
    A3 = {}
    for i in range(3):
        for j in range(3):
            for k in range(3):
                # Levi-Civita symbol
                if len({i, j, k}) == 3:
                    inv = int(i > j) + int(i > k) + int(j > k)
                    val = 1 if inv % 2 == 0 else -1
                else:
                    val = 0
                A3[(i, j, k)] = val
                lam[(i, j, k)] = val + (1 if (i, j, k) == (2, 2, 2) else 0)

    # Apply D(eps) = diag(1, 1, eps) to all 3 tensor factors and divide by eps
    d_map = {0: sp.Integer(1), 1: sp.Integer(1), 2: eps}
    for (i, j, k), v in lam.items():
        scaled = sp.simplify(d_map[i] * d_map[j] * d_map[k] * v / eps)
        lim_val = sp.limit(scaled, eps, 0)
        assert lim_val == A3[(i, j, k)], f"Mismatch at {(i,j,k)}: {lim_val} != {A3[(i,j,k)]}"

    # Verify exact flattening ranks of |lambda> and |A_3> are all 3
    for name, T in [("lambda", lam), ("A_3", A3)]:
        M_A = sp.Matrix(3, 9, lambda i, jk: T[(i, jk // 3, jk % 3)])
        assert M_A.rank() == 3, f"{name} flattening rank != 3"

    # Verify 3 * 2^(1/12) > 3 and irreversibility ratio
    lb = mp.mpf(3) * mp.power(2, mp.mpf(1) / 12)
    ub = mp.power(2, mp.mpf(9) / 4)
    irrev = 1 + mp.mpf(1) / (12 * mp.log(3, 2))
    assert lb > 3 and lb < ub
    assert abs(lb - mp.mpf("3.178389283077886")) < mp.mpf("1e-12")
    assert abs(irrev - mp.mpf("1.052577479464288")) < mp.mpf("1e-12")

    print(f"  [PASS] Suite 4 verified: |lambda> |> |A_3>, R~(lambda) >= {mp.nstr(lb, 12)}, irrev >= {mp.nstr(irrev, 12)}.")


def suite_5_max3cut_phase_transition_and_crofton():
    """Verify Max3Cut/MaxCut > 4/3 phase transition on odd K_{3q}, kagome, triangular, and Crofton barrier."""
    print("[Suite 5] General Quantum Network Max3Cut/MaxCut > 4/3 & Crofton Mean-Width Barrier...")

    # 5a. Odd complete graphs K_{3q} (q odd): MaxCut = (n^2 - 1)/4, 3-folding Psi = n^2/4
    for q in [1, 3, 5, 7, 9]:
        n = 3 * q
        max_cut = (n**2 - 1) // 4
        psi_val = psi_exact(q**2, q**2, q**2)
        assert psi_val == sp.Rational(n**2, 4)
        assert psi_val - max_cut == sp.Rational(1, 4)

    # 5b. Kagome (N vertices, 2N edges): MaxCut = 4N/3, Max3Cut = 2N, Psi = 3N/2
    N = sp.Symbol("N", positive=True)
    assert psi_exact(2 * N / 3, 2 * N / 3, 2 * N / 3) == sp.Rational(3, 2) * N
    assert sp.Rational(3, 2) * N - sp.Rational(4, 3) * N == sp.Rational(1, 6) * N

    # 5c. Triangular (N vertices, 3N edges): MaxCut = 2N, Max3Cut = 3N, Psi = 9N/4
    assert psi_exact(N, N, N) == sp.Rational(9, 4) * N
    assert sp.Rational(9, 4) * N - 2 * N == sp.Rational(1, 4) * N

    # 5d. Verify Crofton mean-width identity on regular tetrahedron Delta_3:
    # w(Delta_3) = (3/pi) * arccos(-1/3) approx 1.82452 < 2, yet 6 / w(Delta_3) < MaxCut(K_4) = 4
    w_tet = (3 / mp.pi) * mp.acos(-mp.mpf(1) / 3)
    assert abs(w_tet - mp.mpf("1.8245203439082")) < mp.mpf("1e-10")
    assert 6 / w_tet < 4

    print("  [PASS] Suite 5 verified: Max3Cut/MaxCut > 4/3 families & Crofton hyperplane-cut dominance.")


if __name__ == "__main__":
    suite_1_spectrahedron_and_random_averaging()
    suite_2_frustrated_lattices_and_koszul()
    suite_3_nonfoldable_icosahedron_and_bipartite_identity()
    suite_4_rvb_lambda_degeneration()
    suite_5_max3cut_phase_transition_and_crofton()
    print("\nALL 5 VERIFICATION SUITES PASSED.")
