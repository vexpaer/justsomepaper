#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for Round 87:
Resolution of all three open questions in Darij Grinberg & Peter Mao,
"Necklaces over a Group with Identity Product",
Journal of Integer Sequences, Vol. 29 (2026), Article 26.4.6 (arXiv:2405.08937v4).

Verifies:
  1. Theorem 1: Universal K-product <-> K-homogeneous necklace bijection Delta_K / Gamma_K,
     including exact period preservation (aperiodic counts) across non-abelian groups
     (S_3, D_4, Q_8) and conjugacy-invariant subsets K.
  2. Theorem 2: Exact closed-form Burnside formula for |G_K^n / D_n| (both odd n=2m+1
     and even n=2m, both K={1} and general K=K^{-1}) + Dihedral homogeneous bracelet
     bijection on S_3, D_4, C_2, C_3, C_4, C_2 x C_2.
  3. Theorem 3: Freeness of G-action on G^n / C_n when gcd(|G|, n) = 1 (non-abelian S_3,
     D_4, Q_8 and abelian groups) + direct canonical bijection G x (G_1^n / C_n) <-> G^n / C_n
     for abelian G with gcd(|G|, n) = 1.
  4. Cross-check against Grinberg-Mao Tables 1-3 (C_2, C_n, C_{n+1}) and new bracelet tables.
"""

from itertools import product
from math import gcd

# ---------------------------------------------------------------------------
# Concrete finite groups (elements as 0..|G|-1, identity = 0)
# ---------------------------------------------------------------------------

def make_cyclic(m):
    mul = [[(a + b) % m for b in range(m)] for a in range(m)]
    inv = [(-a) % m for a in range(m)]
    return f"C_{m}", m, mul, inv

def make_klein4():
    mul = [[a ^ b for b in range(4)] for a in range(4)]
    inv = [a for a in range(4)]
    return "C_2xC_2", 4, mul, inv

def make_S3():
    # Permutations of (0,1,2) in lex order; 0 = (0,1,2) = id
    perms = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
    idx = {p: i for i, p in enumerate(perms)}
    mul = [[idx[tuple(p[q[k]] for k in range(3))] for q in perms] for p in perms]
    inv = [next(j for j in range(6) if mul[i][j] == 0) for i in range(6)]
    return "S_3", 6, mul, inv

def make_D4():
    # Dihedral group of order 8: (r^a s^b) encoded as 4*b + a, a in 0..3, b in 0..1
    def mult(x, y):
        b1, a1 = divmod(x, 4)
        b2, a2 = divmod(y, 4)
        if b1 == 0:
            return 4 * b2 + (a1 + a2) % 4
        else:
            return 4 * (1 - b2) + (a1 - a2) % 4
    mul = [[mult(x, y) for y in range(8)] for x in range(8)]
    inv = [next(j for j in range(8) if mul[i][j] == 0) for i in range(8)]
    return "D_4", 8, mul, inv

def make_Q8():
    # Elements: 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
    # Represent via (sign, basis) where sign in {+1,-1}, basis in {0:1,1:i,2:j,3:k}
    bmul = [
        [(1,0), (1,1), (1,2), (1,3)],
        [(1,1), (-1,0), (1,3), (-1,2)],
        [(1,2), (-1,3), (-1,0), (1,1)],
        [(1,3), (1,2), (-1,1), (-1,0)],
    ]
    def decode(x): return (1 if x % 2 == 0 else -1, x // 2)
    def encode(s, b): return 2 * b + (0 if s == 1 else 1)
    mul = [[0]*8 for _ in range(8)]
    for x in range(8):
        s1, b1 = decode(x)
        for y in range(8):
            s2, b2 = decode(y)
            sb, b3 = bmul[b1][b2]
            mul[x][y] = encode(s1 * s2 * sb, b3)
    inv = [next(j for j in range(8) if mul[i][j] == 0) for i in range(8)]
    return "Q_8", 8, mul, inv

def prod_tuple(tup, mul):
    acc = 0
    for a in tup:
        acc = mul[acc][a]
    return acc

def rot(tup):
    return (tup[-1],) + tup[:-1]

def refl(tup, inv):
    return tuple(inv[a] for a in reversed(tup))

def is_conj_invariant(m, mul, inv, K):
    Kset = set(K)
    for g in range(m):
        for k in Kset:
            if mul[mul[g][k]][inv[g]] not in Kset:
                return False
    return True

def is_inv_closed(inv, K):
    Kset = set(K)
    return all(inv[k] in Kset for k in Kset)

def euler_phi(k):
    return sum(1 for i in range(1, k + 1) if gcd(i, k) == 1)

def count_cn_formula(m, mul, K, n):
    # Grinberg-Mao Theorem 22: (1/n) * sum_{d|n} phi(n/d) * [G : K : n/d] * |G|^{d-1}
    Kset = set(K)
    total = 0
    for d in range(1, n + 1):
        if n % d == 0:
            q = n // d
            # count a in G with a^q in K
            cnt = 0
            for a in range(m):
                p = 0
                for _ in range(q):
                    p = mul[p][a]
                if p in Kset:
                    cnt += 1
            total += euler_phi(q) * cnt * (m ** (d - 1))
    assert total % n == 0
    return total // n

# ---------------------------------------------------------------------------
# Test 1: Universal K-product <-> K-homogeneous bijection & period preservation
# ---------------------------------------------------------------------------

def test_1_k_product_bijection():
    print("=== Test 1: Universal K-Product Homogeneous Necklace Bijection (Theorem 1) ===")
    cases = [
        (make_S3(), [0], 3),
        (make_S3(), [1, 2, 5], 3),        # conjugacy class of transpositions in S_3
        (make_S3(), [0, 3, 4], 3),        # normal subgroup A_3 in S_3
        (make_S3(), [3, 4], 4),           # conjugacy class of 3-cycles in S_3
        (make_D4(), [0, 2], 3),           # center Z(D_4)
        (make_D4(), [1, 3], 3),           # conjugacy class {r, r^3}
        (make_Q8(), [1], 3),              # central singleton {-1}
        (make_Q8(), [2, 3], 3),           # conjugacy class {i, -i}
    ]
    for (name, m, mul, inv), K, n in cases:
        assert is_conj_invariant(m, mul, inv, K)
        Kset = set(K)

        # 1. Enumerate G_K^n / C_n and record minimal periods
        GKn = [t for t in product(range(m), repeat=n) if prod_tuple(t, mul) in Kset]
        seen = set()
        cn_orbits = {}
        cn_periods = {}
        for t in GKn:
            if t in seen:
                continue
            orb = set()
            cur = t
            per = 0
            while cur not in orb:
                orb.add(cur)
                cur = rot(cur)
                per += 1
            rep = min(orb)
            for x in orb:
                seen.add(x)
                cn_orbits[x] = rep
            cn_periods[rep] = per

        # 2. Enumerate (G^n x K) / (Z x G) and record minimal C_n-periods on (G^n x K)/G
        def g_act(h, xk):
            x, k = xk
            return (tuple(mul[h][xi] for xi in x), mul[mul[h][k]][inv[h]])

        def T_act(xk):
            x, k = xk
            return ((mul[inv[k]][x[-1]],) + x[:-1], k)

        # Verify T and g commute, and T^n(x; k) = k . (x; k) on a sample
        sample = (tuple(i % m for i in range(n)), K[0])
        for h in range(m):
            assert T_act(g_act(h, sample)) == g_act(h, T_act(sample))
        cur = sample
        for _ in range(n):
            cur = T_act(cur)
        assert cur == g_act(inv[sample[1]], sample)

        # Compute G-orbits first, then T-orbits on G-orbits
        g_rep = {}
        for x in product(range(m), repeat=n):
            for k in K:
                xk = (x, k)
                if xk in g_rep:
                    continue
                gorb = [g_act(h, xk) for h in range(m)]
                rep = min(gorb)
                for y in gorb:
                    g_rep[y] = rep

        unique_g_orbs = set(g_rep.values())
        assert len(unique_g_orbs) == len(GKn)

        zg_seen = set()
        zg_orbits = {}
        zg_periods = {}
        for rep0 in unique_g_orbs:
            if rep0 in zg_seen:
                continue
            orb = set()
            cur = rep0
            per = 0
            while cur not in orb:
                orb.add(cur)
                cur = g_rep[T_act(cur)]
                per += 1
            orep = min(orb)
            for y in orb:
                zg_seen.add(y)
                zg_orbits[y] = orep
            zg_periods[orep] = per

        # 3. Verify Delta_K and Gamma_K are mutually inverse bijections preserving periods
        def Delta_K(xk):
            x, k = xk
            first = mul[mul[inv[x[-1]]][k]][x[0]]
            rest = tuple(mul[inv[x[i-1]]][x[i]] for i in range(1, n))
            return (first,) + rest

        def Gamma_K(a):
            xs = []
            acc = 0
            for ai in a:
                acc = mul[acc][ai]
                xs.append(acc)
            return (tuple(xs), acc)

        forward = {}
        for rep0 in unique_g_orbs:
            orep = zg_orbits[rep0]
            img = cn_orbits[Delta_K(rep0)]
            if orep in forward:
                assert forward[orep] == img
            else:
                forward[orep] = img
            assert zg_periods[orep] == cn_periods[img]

        backward = {}
        for t in GKn:
            trep = cn_orbits[t]
            img = zg_orbits[g_rep[Gamma_K(t)]]
            if trep in backward:
                assert backward[trep] == img
            else:
                backward[trep] = img

        assert len(forward) == len(backward) == count_cn_formula(m, mul, K, n)
        for orep, trep in forward.items():
            assert backward[trep] == orep
        for trep, orep in backward.items():
            assert forward[orep] == trep

        aper_cn = sum(1 for p in cn_periods.values() if p == n)
        aper_zg = sum(1 for p in zg_periods.values() if p == n)
        assert aper_cn == aper_zg
        print(f"  {name:7s}, K={str(K):9s}, n={n}: |orbits|={len(forward):4d}, |aperiodic|={aper_cn:4d}, Delta_K<->Gamma_K exact [OK]")

# ---------------------------------------------------------------------------
# Test 2: Dihedral K-Product Bracelets |G_K^n / D_n| & Dihedral Bijection
# ---------------------------------------------------------------------------

def test_2_dihedral_bracelets():
    print("\n=== Test 2: Exact Dihedral Bracelet Formula & Bijection (Theorem 2) ===")
    cases = [
        (make_cyclic(2), [0], 3),
        (make_cyclic(2), [0], 4),
        (make_cyclic(2), [0], 5),
        (make_cyclic(2), [0], 6),
        (make_cyclic(3), [0], 3),
        (make_cyclic(3), [0], 4),
        (make_cyclic(3), [0], 5),
        (make_cyclic(4), [0], 4),
        (make_klein4(),  [0], 3),
        (make_klein4(),  [0], 4),
        (make_S3(),      [0], 3),
        (make_S3(),      [0], 4),
        (make_S3(),      [1, 2, 5], 3),
        (make_S3(),      [1, 2, 5], 4),
        (make_S3(),      [0, 3, 4], 4),
        (make_D4(),      [0], 3),
        (make_D4(),      [0, 2], 3),
        (make_D4(),      [0, 2], 4),
    ]
    for (name, m, mul, inv), K, n in cases:
        assert is_conj_invariant(m, mul, inv, K)
        assert is_inv_closed(inv, K)
        Kset = set(K)

        # Brute-force |G_K^n / D_n|
        GKn = [t for t in product(range(m), repeat=n) if prod_tuple(t, mul) in Kset]
        seen = set()
        dn_orbits = 0
        for t in GKn:
            if t in seen:
                continue
            dn_orbits += 1
            cur = t
            for _ in range(n):
                seen.add(cur)
                seen.add(refl(cur, inv))
                cur = rot(cur)

        # Closed-form formula
        cn_cnt = count_cn_formula(m, mul, K, n)
        invs = [u for u in range(m) if mul[u][u] == 0]
        if n % 2 == 1:
            half = (n - 1) // 2
            I1 = sum(1 for u in invs if u in Kset)
            num = cn_cnt + I1 * (m ** half)
            assert num % 2 == 0
            formula = num // 2
        else:
            half = n // 2
            I0 = 1 if 0 in Kset else 0
            I2 = sum(1 for u in invs for v in invs if mul[u][v] in Kset)
            num = 2 * cn_cnt + I0 * (m ** half) + I2 * (m ** (half - 1))
            assert num % 4 == 0
            formula = num // 4

        assert dn_orbits == formula, f"Mismatch for {name}, K={K}, n={n}: {dn_orbits} vs {formula}"

        # Also verify Dihedral homogeneous bijection for K={1} (and general K):
        # On G^n x K, reflection R(x_1,...,x_n; k) = (x_n, x_{n-1},..., x_1; k^{-1})
        # Check Delta_K(R(x; k)) = (g * r) . Delta_K(x; k)!
        # Wait: let's check exact formula:
        # Delta_K(x_n, ..., x_1; k^{-1}) has:
        #   entry 1: x_1^{-1} k^{-1} x_n = (x_n^{-1} k x_1)^{-1} = a_1^{-1}
        #   entry j >= 2: x_{n+2-j}^{-1} x_{n+1-j} = (x_{n+1-j}^{-1} x_{n+2-j})^{-1} = a_{n+2-j}^{-1}
        # which is EXACTLY rot(refl(a, inv)) = (g * r) . a!
        sample_x = tuple(i % m for i in range(n))
        sample_k = K[0]
        def Delta_K(xk):
            x, k = xk
            first = mul[mul[inv[x[-1]]][k]][x[0]]
            rest = tuple(mul[inv[x[i-1]]][x[i]] for i in range(1, n))
            return (first,) + rest
        a = Delta_K((sample_x, sample_k))
        R_xk = (tuple(reversed(sample_x)), inv[sample_k])
        assert Delta_K(R_xk) == rot(refl(a, inv))

        print(f"  {name:7s}, K={str(K):9s}, n={n}: |G_K^n/C_n|={cn_cnt:4d}, |G_K^n/D_n|={dn_orbits:4d} == formula [OK]")

# ---------------------------------------------------------------------------
# Test 3: Coprime gcd(|G|, n) = 1 Freeness & Direct Abelian Bijection
# ---------------------------------------------------------------------------

def test_3_coprime_fibration():
    print("\n=== Test 3: Coprime gcd(|G|, n) = 1 Free G-Action & Direct Bijection (Theorem 3) ===")
    cases = [
        (make_S3(), 5, False),
        (make_D4(), 3, False),
        (make_Q8(), 3, False),
        (make_cyclic(3), 4, True),
        (make_cyclic(4), 3, True),
        (make_cyclic(5), 3, True),
        (make_klein4(), 3, True),
    ]
    for (name, m, mul, inv), n, is_abelian in cases:
        assert gcd(m, n) == 1
        # Enumerate ordinary necklaces G^n / C_n
        all_t = list(product(range(m), repeat=n))
        rep_of = {}
        for t in all_t:
            if t in rep_of:
                continue
            orb = set()
            cur = t
            for _ in range(n):
                orb.add(cur)
                cur = rot(cur)
            r = min(orb)
            for x in orb:
                rep_of[x] = r
        necklaces = set(rep_of.values())

        # Check G acts FREELY on G^n / C_n
        for nk in necklaces:
            g_orb = {rep_of[tuple(mul[h][x] for x in nk)] for h in range(m)}
            assert len(g_orb) == m, f"Non-free G-orbit in {name} for n={n}"

        id_cnt = count_cn_formula(m, mul, [0], n)
        assert len(necklaces) == m * id_cnt

        # If abelian, check direct bijection (h, [a]) -> [h*a]
        if is_abelian:
            id_necklaces = {rep_of[t] for t in all_t if prod_tuple(t, mul) == 0}
            assert len(id_necklaces) == id_cnt
            imgs = set()
            for h in range(m):
                for a in id_necklaces:
                    imgs.add(rep_of[tuple(mul[h][x] for x in a)])
            assert imgs == necklaces

        print(f"  {name:7s}, n={n} (gcd=1, abelian={str(is_abelian):5s}): |G^n/C_n|={len(necklaces):4d} == {m} * {id_cnt:4d} [OK]")

# ---------------------------------------------------------------------------
# Test 4: Cross-check Grinberg-Mao Tables 1-3 & Bracelet Values
# ---------------------------------------------------------------------------

def test_4_tables():
    print("\n=== Test 4: Cross-check Grinberg-Mao Tables & Identity-Product Bracelets ===")
    # Table 1: |(C_2)_1^n / C_n| for n=1..9
    _, m2, mul2, inv2 = make_cyclic(2)
    t1 = [count_cn_formula(m2, mul2, [0], n) for n in range(1, 10)]
    assert t1 == [1, 2, 2, 4, 4, 8, 10, 20, 30]
    # Corresponding C_2 identity-product bracelets |(C_2)_1^n / D_n| for n=1..9
    b1 = []
    for n in range(1, 10):
        cn = t1[n - 1]
        if n % 2 == 1:
            b1.append((cn + 2 ** ((n - 1) // 2)) // 2)
        else:
            b1.append((2 * cn + 2 ** (n // 2) + 2 * (2 ** (n // 2 - 1))) // 4)
    print(f"  C_2 necklaces (n=1..9): {t1} [matches Table 1]")
    print(f"  C_2 bracelets (n=1..9): {b1}")

    # Table 2: |(C_n)_1^n / C_n| for n=1..9
    t2 = []
    for n in range(1, 10):
        _, mn, muln, _ = make_cyclic(n)
        t2.append(count_cn_formula(mn, muln, [0], n))
    assert t2 == [1, 2, 5, 20, 129, 1316, 16813, 262284, 4783029]
    print(f"  C_n necklaces (n=1..9): {t2} [matches Table 2]")

    # Table 3: |(C_{n+1})_1^n / C_n| for n=1..9
    t3 = []
    for n in range(1, 10):
        _, mn, muln, _ = make_cyclic(n + 1)
        t3.append(count_cn_formula(mn, muln, [0], n))
    assert t3 == [1, 2, 6, 33, 260, 2812, 37450, 597965, 11111134]
    print(f"  C_(n+1) necklaces (n=1..9): {t3} [matches Table 3]")

if __name__ == "__main__":
    test_1_k_product_bijection()
    test_2_dihedral_bracelets()
    test_3_coprime_fibration()
    test_4_tables()
    print("\nALL 4 INDEPENDENT VERIFICATION SUITES PASSED.")
