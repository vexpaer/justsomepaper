#!/usr/bin/env python3
"""
Independent exact-arithmetic verification of all 4 theorems for MathOverflow 518328:
"D-stability for a structured bipartite sign pattern: is this characterised?"
"""
from fractions import Fraction
import sympy as sp


def det_exact(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    total = Fraction(0)
    for col in range(n):
        sub = [[M[r][c] for c in range(n) if c != col] for r in range(1, n)]
        sign = 1 if col % 2 == 0 else -1
        total += sign * M[0][col] * det_exact(sub)
    return total


def principal_minors_4x4(A):
    minors = []
    for i in range(4):
        minors.append(A[i][i])
    for i in range(4):
        for j in range(i + 1, 4):
            sub = [[A[r][c] for c in (i, j)] for r in (i, j)]
            minors.append(det_exact(sub))
    for i in range(4):
        for j in range(i + 1, 4):
            for k in range(j + 1, 4):
                sub = [[A[r][c] for c in (i, j, k)] for r in (i, j, k)]
                minors.append(det_exact(sub))
    minors.append(det_exact(A))
    return minors


def hurwitz_delta3_exact(A):
    a1 = sum(A[i][i] for i in range(4))
    a2 = sum(
        det_exact([[A[r][c] for c in (i, j)] for r in (i, j)])
        for i in range(4) for j in range(i + 1, 4)
    )
    a3 = sum(
        det_exact([[A[r][c] for c in (i, j, k)] for r in (i, j, k)])
        for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)
    )
    a4 = det_exact(A)
    return a1 * a2 * a3 - a3 * a3 - a1 * a1 * a4


def scale_rows(d, A):
    return [[d[i] * A[i][j] for j in range(len(A))] for i in range(len(A))]


def test_theorem_1():
    print("[Test 1] Q1 Refutation (S M S >= 0 and M in P =/=> D-stable)...")
    M_pos = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(6, 5)],
        [Fraction(7, 5), Fraction(1), Fraction(5, 4), Fraction(1, 2)],
        [Fraction(0), Fraction(3, 5), Fraction(1), Fraction(4, 3)],
        [Fraction(4, 5), Fraction(3, 2), Fraction(0), Fraction(1)],
    ]
    assert all(M_pos[i][j] >= 0 for i in range(4) for j in range(4))
    minors_pos = principal_minors_4x4(M_pos)
    assert len(minors_pos) == 15 and all(m > 0 for m in minors_pos)
    d3_pos = hurwitz_delta3_exact(M_pos)
    assert d3_pos == Fraction(-13617, 500) and d3_pos < 0

    M_bip = [
        [Fraction(1), Fraction(0), Fraction(-9, 10), Fraction(-1, 10)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(-1, 2)],
        [Fraction(-1), Fraction(-3, 2), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(3, 2), Fraction(1)],
    ]
    S = [1, 1, -1, -1]
    assert all(S[i] * M_bip[i][j] * S[j] >= 0 for i in range(4) for j in range(4))
    minors_bip = principal_minors_4x4(M_bip)
    assert len(minors_bip) == 15 and all(m > 0 for m in minors_bip)
    d3_bip = hurwitz_delta3_exact(M_bip)
    assert d3_bip > 0

    D_bip = [Fraction(20000), Fraction(1), Fraction(8), Fraction(1)]
    d3_scaled = hurwitz_delta3_exact(scale_rows(D_bip, M_bip))
    assert d3_scaled == Fraction(-2886332361399) and d3_scaled < 0
    print(f"  PASS: M_pos min minor = {min(minors_pos)}, Delta3(M_pos) = {d3_pos}")
    print(f"  PASS: Delta3(M_bip) = {d3_bip} > 0, Delta3(D_bip M_bip) = {d3_scaled} < 0")


def test_theorem_2():
    print("[Test 2] Weighted Diagonal Lyapunov Stability Sharpness...")
    B2 = [
        [Fraction(1), Fraction(-1, 10)],
        [Fraction(-5), Fraction(1)],
    ]
    assert det_exact(B2) == Fraction(1, 2) > 0
    S2 = [[B2[i][j] + B2[j][i] for j in range(2)] for i in range(2)]
    assert det_exact(S2) == Fraction(-2201, 100) < 0
    assert sum(S2[i][j] for i in range(2) for j in range(2)) == Fraction(-31, 5) < 0

    h2 = [Fraction(10), Fraction(1, 5)]
    HB2 = scale_rows(h2, B2)
    sym_HB2 = [[HB2[i][j] + HB2[j][i] for j in range(2)] for i in range(2)]
    assert sym_HB2[0][0] == Fraction(20) > 0
    assert det_exact(sym_HB2) == Fraction(4) > 0
    print("  PASS: det(B2)=1/2 > 0, det(B2+B2^T)=-2201/100 < 0, H B2 + B2^T H > 0")


def test_theorem_3():
    print("[Test 3] 4x4 Bipartite I_2 Symbolic 38-Monomial Identity...")
    d1, d2, d3, d4, rho, a, b, c, d = sp.symbols("d1 d2 d3 d4 rho a b c d")
    B = sp.Matrix([
        [1, rho, -a, 0],
        [rho, 1, 0, -b],
        [-c, 0, 1, rho],
        [0, -d, rho, 1],
    ])
    M = sp.diag(d1, d2, d3, d4) * B
    a1 = M.trace()
    a2 = sum(M[[i, j], [i, j]].det() for i in range(4) for j in range(i + 1, 4))
    a3 = sum(M[[i, j, k], [i, j, k]].det() for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4))
    a4 = M.det()
    delta3_sym = sp.expand(a1 * a2 * a3 - a3**2 - a1**2 * a4)

    r = rho**2
    u = 1 - r
    ac, bd, ad, bc = a * c, b * d, a * d, b * c
    x = u - ac
    y = u - bd
    c3210 = u * x
    c3201 = u * y
    c3120 = (x + r) * x
    c1302 = (y + r) * y
    c3111 = 2 * x + (2 * ac + ad + bc) * r
    c1311 = 2 * y + (2 * bd + ad + bc) * r
    c2211 = 2 * (ad + bc) * r + 4 * u * r + 2 * u * (x + y) + x * bd + y * ac
    c2121 = 4 * x + 2 * (ac + ad + bc + u) * r
    c1212 = 4 * y + 2 * (bd + ad + bc + u) * r
    c2112 = 2 * (ad + bc) * r + 4 * u * r + u * (x + y) + x * bd + y * ac + x + y

    rhs = (
        c3210 * (d1**3 * d2**2 * d3 + d1**2 * d2**3 * d3 + d1 * d3**3 * d4**2 + d1 * d3**2 * d4**3)
        + c3201 * (d1**3 * d2**2 * d4 + d1**2 * d2**3 * d4 + d2 * d3**3 * d4**2 + d2 * d3**2 * d4**3)
        + c3120 * (d1**3 * d2 * d3**2 + d1**3 * d3**2 * d4 + d1**2 * d2 * d3**3 + d1**2 * d3**3 * d4)
        + c1302 * (d1 * d2**3 * d4**2 + d1 * d2**2 * d4**3 + d2**3 * d3 * d4**2 + d2**2 * d3 * d4**3)
        + x * (d1**3 * d3 * d4**2 + d1**2 * d3 * d4**3 + d1 * d2**3 * d3**2 + d1 * d2**2 * d3**3)
        + y * (d1**3 * d2 * d4**2 + d1**2 * d2 * d4**3 + d2**3 * d3**2 * d4 + d2**2 * d3**3 * d4)
        + 2 * x * (d1**2 * d2**2 * d3**2 + d1**2 * d3**2 * d4**2)
        + 2 * y * (d1**2 * d2**2 * d4**2 + d2**2 * d3**2 * d4**2)
        + c3111 * (d1**3 * d2 * d3 * d4 + d1 * d2 * d3**3 * d4)
        + c1311 * (d1 * d2**3 * d3 * d4 + d1 * d2 * d3 * d4**3)
        + c2211 * (d1**2 * d2**2 * d3 * d4 + d1 * d2 * d3**2 * d4**2)
        + c2121 * (d1**2 * d2 * d3**2 * d4)
        + c1212 * (d1 * d2**2 * d3 * d4**2)
        + c2112 * (d1**2 * d2 * d3 * d4**2 + d1 * d2**2 * d3**2 * d4)
    )
    assert sp.expand(delta3_sym - rhs) == 0
    poly = sp.Poly(delta3_sym, d1, d2, d3, d4)
    assert len(poly.terms()) == 38
    print("  PASS: Exact 38-monomial identity Delta3(D B_I2) == delta3_I2_rhs verified!")


def test_theorem_4():
    print("[Test 4] Strict Separation: B_sep is P-matrix & D-stable, yet NOT LDS...")
    B_sep = [
        [Fraction(1), Fraction(19, 20), Fraction(0), Fraction(-3, 1000)],
        [Fraction(19, 20), Fraction(1), Fraction(-1, 20), Fraction(-1, 20)],
        [Fraction(0), Fraction(-3, 2), Fraction(1), Fraction(19, 20)],
        [Fraction(-9), Fraction(-9), Fraction(19, 20), Fraction(1)],
    ]
    S = [1, 1, -1, -1]
    assert all(S[i] * B_sep[i][j] * S[j] >= 0 for i in range(4) for j in range(4))
    minors = principal_minors_4x4(B_sep)
    assert len(minors) == 15 and all(m > 0 for m in minors)

    # Verify ALL 38 monomials of Delta3(D B_sep) are strictly positive (exact rational)
    d1, d2, d3, d4 = sp.symbols("d1 d2 d3 d4")
    B_sp = sp.Matrix([[sp.Rational(B_sep[i][j].numerator, B_sep[i][j].denominator) for j in range(4)] for i in range(4)])
    M_sp = sp.diag(d1, d2, d3, d4) * B_sp
    a1 = M_sp.trace()
    a2 = sum(M_sp[[i, j], [i, j]].det() for i in range(4) for j in range(i + 1, 4))
    a3 = sum(M_sp[[i, j, k], [i, j, k]].det() for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4))
    a4 = M_sp.det()
    delta3_sep = sp.expand(a1 * a2 * a3 - a3**2 - a1**2 * a4)
    poly = sp.Poly(delta3_sep, d1, d2, d3, d4)
    coeffs = [c for _, c in poly.terms()]
    assert len(coeffs) == 38 and all(c > 0 for c in coeffs)

    # Rank-2 rational dual V_rat = 10^-5 * V_int
    V_int = [[7786, -8864], [-9623, 8221], [21967, 63373], [-53208, -48691]]
    V_rat = [[Fraction(v, 10**5) for v in row] for row in V_int]
    X_rat = [[sum(V_rat[i][k] * V_rat[j][k] for k in range(2)) for j in range(4)] for i in range(4)]
    diag_BX = [sum(B_sep[i][j] * X_rat[j][i] for j in range(4)) for i in range(4)]
    assert all(x < 0 for x in diag_BX)
    print(f"  PASS: B_sep min minor = {min(minors)}, min of 38 Delta3 monomials = {min(coeffs)}")
    print(f"  PASS: diag(B_sep * X_rat) = {[float(x) for x in diag_BX]} (all < 0)")


if __name__ == "__main__":
    test_theorem_1()
    test_theorem_2()
    test_theorem_3()
    test_theorem_4()
    print("ALL_PASS")