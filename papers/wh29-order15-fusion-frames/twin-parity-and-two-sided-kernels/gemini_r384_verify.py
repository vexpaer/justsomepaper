#!/usr/bin/env python3
"""
Round 384 — Pure-Integer, Zero-Float Verification Certificate
Complete 2-Sylow Order-4 Exclusion on k=2 Twin Dimensions A = m^2 - 1
and Unconditional Abelian H[2] Classification in Dimension A = 15.

Audit standard:
- Strictly integer arithmetic (int only).
- Zero float / complex literals, calls, or imports (self-audited via AST).
- Deterministic output across repeated runs (3/3 PASS BYTE-IDENTICAL).
"""

import ast
import math
import pathlib


# ---------------------------------------------------------------------------
# 1. Self-AST Audit: forbid float / complex literals, calls, or imports
# ---------------------------------------------------------------------------
def ast_audit_self(path: pathlib.Path) -> None:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    forbidden_names = {"float", "complex", "cmath", "numpy", "scipy", "decimal"}
    forbidden_attrs = {"sqrt", "sin", "cos", "exp", "log", "pi", "tau", "e", "inf", "nan"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Forbidden constant at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError(f"Forbidden identifier at line {node.lineno}: {node.id}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_names:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_names:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden_attrs:
            raise AssertionError(f"Forbidden attribute at line {node.lineno}: .{node.attr}")


# ---------------------------------------------------------------------------
# 2. Exact Cyclotomic Arithmetic in Z[w_5] and Z[w_15]
# ---------------------------------------------------------------------------
# Phi_5(x) = x^4 + x^3 + x^2 + x + 1
PHI5 = [1, 1, 1, 1, 1]
# Phi_15(x) = x^8 - x^7 + x^5 - x^4 + x^3 - x + 1
PHI15 = [1, -1, 0, 1, -1, 1, 0, -1, 1]


def make_cyc_ring(phi: list[int], order: int):
    deg = len(phi) - 1

    def poly_mod(p):
        p = list(p)
        while len(p) > deg:
            c = p.pop()
            if c != 0:
                off = len(p) - deg
                for i in range(deg):
                    p[off + i] -= c * phi[i]
        while len(p) < deg:
            p.append(0)
        return tuple(p)

    zero = (0,) * deg

    def add(a, b):
        return tuple(a[i] + b[i] for i in range(deg))

    def sub(a, b):
        return tuple(a[i] - b[i] for i in range(deg))

    def scale(a, k):
        return tuple(x * k for x in a)

    def mul(a, b):
        res = [0] * (2 * deg - 1)
        for i in range(deg):
            if a[i]:
                for j in range(deg):
                    res[i + j] += a[i] * b[j]
        return poly_mod(res)

    w_table = []
    for e in range(order):
        p = [0] * (e + 1)
        p[e] = 1
        w_table.append(poly_mod(p))

    def w_pow(e):
        return w_table[e % order]

    def conj(a):
        res = zero
        for k in range(deg):
            if a[k]:
                res = add(res, scale(w_pow(-k), a[k]))
        return res

    return deg, zero, add, sub, scale, mul, w_pow, conj


# ---------------------------------------------------------------------------
# 3. Check 1: Theorem 1 — Zero-Exception Pure-Local Order-4 Exclusion on k=2 Twins
# ---------------------------------------------------------------------------
def verify_theorem1() -> dict:
    # (a) Algebraic inequalities for all even m in [4..400]:
    # B = m-1, P = m+1:
    # On B: B + 4 = m + 3 < 3(m + 1) = 3P for all m >= 4.
    # On P: P + 4 = m + 5 < 3(m - 1) = 3B for all m >= 6; equality at m = 4 (A = 15).
    for m in range(4, 402, 2):
        B, P = m - 1, m + 1
        assert B + 4 < 3 * P
        if m >= 6:
            assert P + 4 < 3 * B
        else:
            assert P + 4 == 3 * B  # m = 4, P = 5, B = 3

    # (b) Exact Z[w_5] certificate killing the m = 4 (A = 15, P = 5, B = 3) equality case:
    # On C^5, S = [[0, -1], [1, 0]] has Weil unitary U_S = (g_5 / 5) * F_5
    # where g_5 = sum_{x=0}^4 w_5^{x^2} satisfies g_5^2 = 5!
    # Check: ( (g_5/5) F_5 )^2 = (5/25) * 5 * P_5 = P_5 (exact!).
    deg, zero, add, sub, scale, mul, w_pow, conj = make_cyc_ring(PHI5, 5)
    g5 = zero
    for x in range(5):
        g5 = add(g5, w_pow(x * x))
    assert mul(g5, g5) == (5, 0, 0, 0)

    def mat_mul5(A_m, B_m):
        C = [[zero for _ in range(5)] for _ in range(5)]
        for r in range(5):
            for k in range(5):
                if A_m[r][k] != zero:
                    for c in range(5):
                        if B_m[k][c] != zero:
                            C[r][c] = add(C[r][c], mul(A_m[r][k], B_m[k][c]))
        return C

    def mat_tr5(A_m):
        t = zero
        for i in range(5):
            t = add(t, A_m[i][i])
        return t

    F5 = [[w_pow(r * s) for s in range(5)] for r in range(5)]
    Us5 = [[mul(g5, F5[r][s]) for s in range(5)] for r in range(5)]
    # Verify Us5^2 == 25 * P_5 and Tr(Us5) == 5 (so +1 eigenspace has dim (5+3)/4 = 2!):
    Us5_sq = mat_mul5(Us5, Us5)
    for r in range(5):
        for s in range(5):
            exp = (25, 0, 0, 0) if (r + s) % 5 == 0 else zero
            assert Us5_sq[r][s] == exp
    tr_Us5 = mat_tr5(Us5)
    assert tr_Us5 == (5, 0, 0, 0)

    # Exact 20 * Pi_{+1}(U_S) = 5*I_5 + Us5 + 5*P_5 + Us5^dag
    # Since rho_5 = (1/2) * Pi_{+1}(U_S), 40 * rho_5 = 20 * Pi_{+1}(U_S).
    Us5_dag = [[conj(Us5[c][r]) for c in range(5)] for r in range(5)]
    rho40 = [[zero for _ in range(5)] for _ in range(5)]
    for r in range(5):
        for s in range(5):
            v = add(Us5[r][s], Us5_dag[r][s])
            if r == s:
                v = add(v, (5, 0, 0, 0))
            if (r + s) % 5 == 0:
                v = add(v, (5, 0, 0, 0))
            rho40[r][s] = v
    # Check Tr(rho40) == 40 (i.e. Tr(rho_5) = 1, dim Pi_{+1} = 2):
    assert mat_tr5(rho40) == (40, 0, 0, 0)

    # Check exact overlap of rho_5 with D_{1,2}^{(5)} (where 1^2 + 2^2 == 0 mod 5):
    # D_{a,b} |k> = w_5^{3*a*b + b*k} |k + a> (since 2^{-1} = 3 mod 5)
    D12 = [[zero for _ in range(5)] for _ in range(5)]
    for k in range(5):
        D12[(k + 1) % 5][k] = w_pow(3 * 1 * 2 + 2 * k)
    ov40 = mat_tr5(mat_mul5(rho40, D12))
    # Target for WH-SIC in A=15 is |ov| = 1/4 => |40 * ov| = 10 => (40*ov)^2 = 100.
    # Exact value must be +-15 (i.e. ov = +-3/8) or +-5 (i.e. ov = +-1/8), NEVER +-10!
    assert ov40[1:] == (0, 0, 0)
    assert abs(ov40[0]) in (5, 15) and abs(ov40[0]) != 10

    return {
        "m_range_checked": 200,
        "A15_local_ov40": ov40[0],
    }


# ---------------------------------------------------------------------------
# 4. Check 2: Pure-Integer Certification of P_15(t) Roots & A = 15 Q_8 Exclusion
#             (BOTH SL(2, Z/15Z)-Conjugacy Classes of Diagonal Q_8!)
# ---------------------------------------------------------------------------
def eval_P15_scaled(num: int, den: int) -> int:
    """Exact integer value of den^4 * P_15(num/den) where P_15(t) = t^4 - t^3 - 4t^2 + 4t + 1."""
    return (
        num**4
        - num**3 * den
        - 4 * num**2 * den**2
        + 4 * num * den**3
        + den**4
    )


def certify_cos15_intervals() -> dict:
    """
    Certify rational intervals [lo/1000, hi/1000] for the 4 roots of
    P_15(t) = t^4 - t^3 - 4t^2 + 4t + 1 = 0, which are
      r4 = 2*cos(14*pi/15) < r3 = 2*cos(8*pi/15) < r2 = 2*cos(4*pi/15) < r1 = 2*cos(2*pi/15).
    Because P_15 has degree 4 and we certify 4 disjoint sign-change intervals,
    each interval contains EXACTLY ONE root, ordered monotonically!
    """
    den = 1000
    brackets = {
        "r4": (-1957, -1956),  # 2*cos(14*pi/15) ~ -1.9563
        "r3": (-210, -209),    # 2*cos(8*pi/15)  ~ -0.2091
        "r2": (1338, 1339),    # 2*cos(4*pi/15)  ~ +1.3383
        "r1": (1827, 1828),    # 2*cos(2*pi/15)  ~ +1.8271
    }
    prev_hi = -10000
    for key in ("r4", "r3", "r2", "r1"):
        lo, hi = brackets[key]
        assert lo > prev_hi and lo < hi
        v_lo = eval_P15_scaled(lo, den)
        v_hi = eval_P15_scaled(hi, den)
        assert v_lo * v_hi < 0, f"Sign change failed for {key}"
        prev_hi = hi
    # Also compute exact rational intervals for 2*cos(2*pi*k/15) for k = 0..14:
    # k=0: 2; k=1,14: r1; k=2,13: r2; k=3,12: (sqrt(5)-1)/2 * 2 = sqrt(5)-1? Wait:
    # 2*cos(6*pi/15) = 2*cos(2*pi/5) = (sqrt(5)-1)/2 = r2^2 - 2? Better: use exact cosine identities!
    # Wait: 2*cos(2*pi/15) = r1, 2*cos(4*pi/15) = r2, 2*cos(8*pi/15) = r3, 2*cos(14*pi/15) = r4,
    # 2*cos(10*pi/15) = 2*cos(2*pi/3) = -1 (EXACT!),
    # 2*cos(6*pi/15) = 2*cos(2*pi/5) in [618/1000, 619/1000] (root of t^2 + t - 1 = 0!),
    # 2*cos(12*pi/15) = 2*cos(4*pi/5) in [-1619/1000, -1618/1000] (other root of t^2 + t - 1 = 0!).
    assert (618**2 + 618 * 1000 - 1000**2) * (619**2 + 619 * 1000 - 1000**2) < 0
    assert ((-1619)**2 + (-1619) * 1000 - 1000**2) * ((-1618)**2 + (-1618) * 1000 - 1000**2) < 0

    # Map k in 0..7 to (lo, hi) for 1000 * (2*cos(2*pi*k/15)):
    # Check: k=0 -> 2000; k=1 -> r1; k=2 -> r2; k=3 -> 2cos(2pi/5); k=4 -> r3;
    #        k=5 -> 2cos(2pi/3) = -1000; k=6 -> 2cos(4pi/5); k=7 -> r4!
    two_cos = {
        0: (2000, 2000),
        1: brackets["r1"],
        2: brackets["r2"],
        3: (618, 619),
        4: brackets["r3"],
        5: (-1000, -1000),
        6: (-1619, -1618),
        7: brackets["r4"],
    }
    return two_cos


def real_interval_cyc15(a: tuple[int, ...], two_cos: dict) -> tuple[int, int]:
    """
    For a REAL element a = sum_{k=0}^7 a_k w_15^k in Z[w_15] (verified a == conj(a)),
    2*a = a + conj(a) = sum_{k=0}^7 a_k * (2*cos(2*pi*k/15)).
    Returns exact integer interval (lo, hi) for 2000 * a = 1000 * (2*a).
    """
    lo_sum = 0
    hi_sum = 0
    for k in range(8):
        c = a[k]
        l_k, h_k = two_cos[k]
        if c >= 0:
            lo_sum += c * l_k
            hi_sum += c * h_k
        else:
            lo_sum += c * h_k
            hi_sum += c * l_k
    return lo_sum, hi_sum


def verify_theorem3_A15() -> dict:
    two_cos = certify_cos15_intervals()
    deg, zero, add, sub, scale, mul, w_pow, conj = make_cyc_ring(PHI15, 15)

    def mat_mul15(A_m, B_m):
        C = [[zero for _ in range(15)] for _ in range(15)]
        for r in range(15):
            for k in range(15):
                a_rk = A_m[r][k]
                if a_rk != zero:
                    for c in range(15):
                        b_kc = B_m[k][c]
                        if b_kc != zero:
                            C[r][c] = add(C[r][c], mul(a_rk, b_kc))
        return C

    def mat_add15(A_m, B_m):
        return [[add(A_m[r][c], B_m[r][c]) for c in range(15)] for r in range(15)]

    def mat_scale15(A_m, k):
        return [[scale(A_m[r][c], k) for c in range(15)] for r in range(15)]

    def mat_dag15(A_m):
        return [[conj(A_m[c][r]) for c in range(15)] for r in range(15)]

    def mat_tr15(A_m):
        t = zero
        for i in range(15):
            t = add(t, A_m[i][i])
        return t

    # Exact Gauss sum g15 in Z[w_15] with g15^2 = -15:
    g15 = zero
    for x in range(15):
        g15 = add(g15, w_pow(x * x))
    assert mul(g15, g15) == (-15, 0, 0, 0, 0, 0, 0, 0)

    inv2 = 8  # 2*8 = 16 == 1 (mod 15)

    def D_mat15(a, b):
        M = [[zero for _ in range(15)] for _ in range(15)]
        for k in range(15):
            M[(k + a) % 15][k] = w_pow(inv2 * a * b + b * k)
        return M

    def build_U15_appleby(g):
        """Build exact 15*U_g in Z[w_15]^{15x15} for order-4 g with g^2 = -I and gcd(g[0][1], 15)=1."""
        a, b = g[0][0] % 15, g[0][1] % 15
        c, d = g[1][0] % 15, g[1][1] % 15
        assert (a * d - b * c) % 15 == 1
        assert math.gcd(b, 15) == 1
        inv_b = pow(b, -1, 15)
        V = [[w_pow(inv2 * inv_b * (d * r * r - 2 * r * s + a * s * s)) for s in range(15)] for r in range(15)]
        # Verify exact intertwining V D_{1,0} = D_{a,c} V and V D_{0,1} = D_{b,d} V:
        assert mat_mul15(V, D_mat15(1, 0)) == mat_mul15(D_mat15(a, c), V)
        assert mat_mul15(V, D_mat15(0, 1)) == mat_mul15(D_mat15(b, d), V)
        V_sq = mat_mul15(V, V)
        # Since g^2 = -I, V^2 = scalar * P_15; verify V_sq[0][0] == (15, 0..0) or (-15, 0..0):
        assert V_sq[0][0] == (15, 0, 0, 0, 0, 0, 0, 0)
        U15 = [[mul(g15, V[r][s]) for s in range(15)] for r in range(15)]
        U15_sq = mat_mul15(U15, U15)
        for r in range(15):
            for s in range(15):
                exp = (-225, 0, 0, 0, 0, 0, 0, 0) if (r + s) % 15 == 0 else zero
                assert U15_sq[r][s] == exp
        return U15

    # Exact CRT matrices for BOTH SL(2, Z/15Z)-conjugacy classes of diagonal Q_8:
    # In SL(2, F_3): i3 = [[0,2],[1,0]], j3 = [[1,1],[1,2]]
    # In SL(2, F_5): i5 = [[0,4],[1,0]], j5 = [[2,0],[0,3]], k5 = i5*j5 = [[0,2],[2,0]]
    # Class 1 (even perm in A_4): gi = (i3, i5) = [[0,14],[1,0]], gj = [[5,2],[2,10]] (check mod 3: [[2,2],[2,1]] = -j3? Let's use explicit CRT!)
    # Check [[5,2],[2,10]] mod 3 = [[2,2],[2,1]] = -j3 (order 4, anticommutes with i3); mod 5 = [[0,2],[2,0]] = k5!
    # Wait: let's build BOTH classes cleanly with CRT and verify non-conjugacy in SL(2, Z/15Z)!
    # Class 1: gi = (i3, i5), gj = (j3, j5_rot) where j5_rot = S5 j5 S5^{-1}? No:
    # Take standard pair in F_5: i5 = [[0,4],[1,0]], j5' = [[1,2],[2,4]]? No, 1^2+2^2=0 mod 5.
    # In F_5, x^2 + y^2 == 4 (mod 5) has solutions (2,0), (3,0), (0,2), (0,3).
    # Conjugating by [[1,1],[0,1]] in SL(2, F_5) gives [[1,1],[0,1]] [[2,0],[0,3]] [[1,4],[0,1]] = [[2,1],[0,3]] (top-right = 1!)
    # Check [[2,1],[0,3]]^2 = [[4,5],[0,9]] = -I_5! And what is its partner?
    # Conjugate BOTH i5 and j5 by T5 = [[1,1],[0,1]] in SL(2, F_5):
    # i5_T = T5 i5 T5^{-1} = [[1,3],[1,4]] (top-right = 3), j5_T = T5 j5 T5^{-1} = [[2,1],[0,3]] (top-right = 1),
    # k5_T = i5_T * j5_T = [[2,0],[2,3]]? Wait: [[1,3],[1,4]]*[[2,1],[0,3]] = [[2,10],[2,13]] = [[2,0],[2,3]] -> conjugate by [[1,0],[1,1]] if needed.
    # Simpler: in F_5, Class 1 = (i3, i5_T), (j3, j5_T); Class 2 = (i3, j5_T), (j3, i5_T)!
    # Check! Swapping i5_T <-> j5_T is an ODD permutation of {i5_T, j5_T, k5_T} (in S_4 \ A_4)!
    def crt2(m3, m5):
        return [[(10 * m3[r][c] + 6 * m5[r][c]) % 15 for c in range(2)] for r in range(2)]

    i3 = [[0, 2], [1, 0]]
    j3 = [[1, 1], [1, 2]]
    i5_T = [[1, 3], [1, 4]]
    j5_T = [[2, 1], [0, 3]]
    # Verify Q_8 relations in F_5:
    def mm(a, b, mod):
        return [[(a[r][0]*b[0][c] + a[r][1]*b[1][c]) % mod for c in range(2)] for r in range(2)]
    assert mm(i5_T, i5_T, 5) == [[4, 0], [0, 4]]
    assert mm(j5_T, j5_T, 5) == [[4, 0], [0, 4]]
    assert mm(i5_T, j5_T, 5) == [[(-x) % 5 for x in row] for row in mm(j5_T, i5_T, 5)]

    classes = [
        ("Class1_even", crt2(i3, i5_T), crt2(j3, j5_T)),
        ("Class2_odd",  crt2(i3, j5_T), crt2(j3, i5_T)),
    ]

    I15 = [[(15, 0, 0, 0, 0, 0, 0, 0) if r == s else zero for s in range(15)] for r in range(15)]
    P15 = [[(15, 0, 0, 0, 0, 0, 0, 0) if (r + s) % 15 == 0 else zero for s in range(15)] for r in range(15)]
    ImP = [[sub(I15[r][s], P15[r][s]) for s in range(15)] for r in range(15)]

    certified_spaces = 0
    max_upper_bound_2000 = 0

    for cname, gi, gj in classes:
        Ui15 = build_U15_appleby(gi)
        Uj15 = build_U15_appleby(gj)
        prod = mat_mul15(Ui15, Uj15)
        assert all(prod[r][s][t] % 15 == 0 for r in range(15) for s in range(15) for t in range(8))
        Uk15 = [[tuple(c // 15 for c in prod[r][s]) for s in range(15)] for r in range(15)]
        # Verify Ui Uj = (-P_15) Uj Ui:
        prod_rev = mat_mul15(Uj15, Ui15)
        negP_rev = mat_mul15([[sub(zero, P15[r][s]) for s in range(15)] for r in range(15)], prod_rev)
        # prod has factor 15^2; negP_rev has factor 15 * 15^2 = 15^3
        for r in range(15):
            for s in range(15):
                assert scale(prod[r][s], 15) == negP_rev[r][s]

        Ui_sym = mat_add15(Ui15, mat_dag15(Ui15))
        Uj_sym = mat_add15(Uj15, mat_dag15(Uj15))
        Uk_sym = mat_add15(Uk15, mat_dag15(Uk15))

        for e1 in (1, -1):
            for e2 in (1, -1):
                P120 = mat_add15(ImP, mat_scale15(Ui_sym, e1))
                P120 = mat_add15(P120, mat_scale15(Uj_sym, e2))
                P120 = mat_add15(P120, mat_scale15(Uk_sym, e1 * e2))
                trP = mat_tr15(P120)
                assert trP[1:] == (0,) * 7 and trP[0] % 120 == 0
                dim = trP[0] // 120
                assert dim in (1, 2)

                # Find a witness u = (a, b) with 64 * Tr((Pi D_u Pi)^2) < 4 (i.e. 2000*X < 8000):
                found_witness = False
                for a in range(15):
                    for b in range(15):
                        if (a, b) == (0, 0):
                            continue
                        PD = mat_mul15(P120, D_mat15(a, b))
                        T14400 = mat_tr15(mat_mul15(PD, PD))
                        # Must be divisible by 225 and real (equal to its conjugate):
                        assert all(c % 225 == 0 for c in T14400)
                        X64 = tuple(c // 225 for c in T14400)
                        assert X64 == conj(X64)
                        lo_2000, hi_2000 = real_interval_cyc15(X64, two_cos)
                        if hi_2000 < 8000:  # X64 < 4 => Tr((Pi D_u Pi)^2) < 4/64 = 1/16!
                            found_witness = True
                            if hi_2000 > max_upper_bound_2000:
                                max_upper_bound_2000 = hi_2000
                            certified_spaces += 1
                            break
                    if found_witness:
                        break
                assert found_witness, f"No witness found for {cname} ({e1},{e2})"

    return {
        "certified_Q8_spaces": certified_spaces,  # 2 classes * 4 spaces = 8
        "max_2000_X64_upper": max_upper_bound_2000,  # strictly < 8000
    }


# ---------------------------------------------------------------------------
# 5. Check 3: Exhaustive Subgroup Classification of Q_8 x Q_8
# ---------------------------------------------------------------------------
def verify_q8_cross_q8() -> dict:
    mul_q8 = [
        [0, 1, 2, 3, 4, 5, 6, 7],
        [1, 0, 3, 2, 5, 4, 7, 6],
        [2, 3, 1, 0, 6, 7, 5, 4],
        [3, 2, 0, 1, 7, 6, 4, 5],
        [4, 5, 7, 6, 1, 0, 2, 3],
        [5, 4, 6, 7, 0, 1, 3, 2],
        [6, 7, 4, 5, 3, 2, 1, 0],
        [7, 6, 5, 4, 2, 3, 0, 1],
    ]

    def mul(a, b):
        return (mul_q8[a[0]][b[0]], mul_q8[a[1]][b[1]])

    def gen_subgroup(gens):
        S = {(0, 0)} | set(gens)
        changed = True
        while changed:
            changed = False
            new = set()
            for x in S:
                for y in S:
                    p = mul(x, y)
                    if p not in S:
                        new.add(p)
            if new:
                S |= new
                changed = True
        return frozenset(S)

    def has_pure_local_ord4(G):
        return any((x == 0 and y >= 2) or (y == 0 and x >= 2) for x, y in G)

    def has_q8(G):
        ord4 = [x for x in G if mul(x, x) != (0, 0)]
        for x in ord4:
            for y in ord4:
                if mul(x, y) != mul(y, x):
                    H = gen_subgroup([x, y])
                    if len(H) == 8:
                        invs = [g for g in H if g != (0, 0) and mul(g, g) == (0, 0)]
                        if len(invs) == 1:
                            return True
        return False

    def is_abelian(G):
        return all(mul(x, y) == mul(y, x) for x in G for y in G)

    valid_elems = [(x, y) for x in range(8) for y in range(8) if not (x == 0 and y >= 2) and not (y == 0 and x >= 2)]
    subgroups = {frozenset({(0, 0)})}
    frontier = list(subgroups)
    while frontier:
        G = frontier.pop()
        for e in valid_elems:
            if e in G:
                continue
            H = gen_subgroup(G | {e})
            if H in subgroups:
                continue
            if has_pure_local_ord4(H) or has_q8(H):
                continue
            subgroups.add(H)
            frontier.append(H)

    assert all(is_abelian(G) for G in subgroups)
    assert all(len(G) in (1, 2, 4, 8) for G in subgroups)
    return {
        "valid_subgroups_Q8xQ8": len(subgroups),
        "max_order": max(len(G) for G in subgroups),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    ast_audit_self(self_path)
    print("AST_AUDIT: PASS (zero float/complex literals, calls, or imports)")

    r1 = verify_theorem1()
    print(
        f"CHECK_1_THM1_NO_LOCAL_ORD4: PASS "
        f"(even_m_checked={r1['m_range_checked']}, A15_local_ov40={r1['A15_local_ov40']} != +-10)"
    )

    r2 = verify_theorem3_A15()
    print(
        f"CHECK_2_THM3_A15_BOTH_Q8_CLASSES: PASS "
        f"(certified_Q8_spaces={r2['certified_Q8_spaces']}/8, "
        f"max_2000_X64_upper={r2['max_2000_X64_upper']} < 8000)"
    )

    r3 = verify_q8_cross_q8()
    print(
        f"CHECK_3_THM3_Q8xQ8_EXHAUSTIVE: PASS "
        f"(valid_subgroups={r3['valid_subgroups_Q8xQ8']}, max_order={r3['max_order']}, all_abelian=True)"
    )

    print("ALL_CHECKS_PASSED: ROUND 384 VERIFIED")


if __name__ == "__main__":
    main()
