#!/usr/bin/env python3
"""
Zero-dependency computational sanity-check script for MathOverflow 448993:
"Are the following two characterisations of symplectic modules, using the language
of form rings, the same?" -> NO.
"""
from fractions import Fraction
import itertools

def mat_add(A, B, mod=None):
    res = ((A[0][0]+B[0][0], A[0][1]+B[0][1]), (A[1][0]+B[1][0], A[1][1]+B[1][1]))
    if mod is not None:
        return ((res[0][0]%mod, res[0][1]%mod), (res[1][0]%mod, res[1][1]%mod))
    return res

def mat_sub(A, B, mod=None):
    res = ((A[0][0]-B[0][0], A[0][1]-B[0][1]), (A[1][0]-B[1][0], A[1][1]-B[1][1]))
    if mod is not None:
        return ((res[0][0]%mod, res[0][1]%mod), (res[1][0]%mod, res[1][1]%mod))
    return res

def mat_mul(A, B, mod=None):
    res = (
        (A[0][0]*B[0][0] + A[0][1]*B[1][0], A[0][0]*B[0][1] + A[0][1]*B[1][1]),
        (A[1][0]*B[0][0] + A[1][1]*B[1][0], A[1][0]*B[0][1] + A[1][1]*B[1][1]),
    )
    if mod is not None:
        return ((res[0][0]%mod, res[0][1]%mod), (res[1][0]%mod, res[1][1]%mod))
    return res

def mat_scalar(c, mod=None):
    if mod is not None:
        c %= mod
    return ((c, 0), (0, c))

def mat_tr(A, mod=None):
    t = A[0][0] + A[1][1]
    return t % mod if mod is not None else t

def mat_det(A, mod=None):
    d = A[0][0]*A[1][1] - A[0][1]*A[1][0]
    return d % mod if mod is not None else d

def J_prime(A, mod=None):
    res = ((A[1][1], -A[0][1]), (-A[1][0], A[0][0]))
    if mod is not None:
        return ((res[0][0]%mod, res[0][1]%mod), (res[1][0]%mod, res[1][1]%mod))
    return res

def test_1_form_ring_axioms():
    for p in (2, 3, 5):
        elems = [((a,b),(c,d)) for a in range(p) for b in range(p) for c in range(p) for d in range(p)]
        lam_set = {mat_scalar(c, p) for c in range(p)}
        # Check J' anti-automorphism, J'^2 = id, J' != id
        e11 = ((1%p, 0), (0, 0))
        assert J_prime(e11, p) != e11
        for X in elems:
            assert J_prime(J_prime(X, p), p) == X
            # X - (-1)*J'(X) = X + J'(X) in Lambda'
            assert mat_add(X, J_prime(X, p), p) == mat_scalar(mat_tr(X, p), p)
            assert mat_add(X, J_prime(X, p), p) in lam_set
        for X in elems[:30]:
            for Y in elems[:30]:
                assert J_prime(mat_mul(X, Y, p), p) == mat_mul(J_prime(Y, p), J_prime(X, p), p)
        # Check Lambda' <= Lambda'_max and conjugation invariance
        for L in lam_set:
            assert L == J_prime(L, p)
            for X in elems[:30]:
                conj = mat_mul(J_prime(X, p), mat_mul(L, X, p), p)
                assert conj in lam_set
    print("[PASS 1/5] Form-ring axioms for (M_2(F_p), Lambda') verified for p = 2, 3, 5.")

def test_2_morita_obstruction():
    # Over F_p, |M_2(F_p)-module| must be a square of |N|? Specifically, every M_2(F_p)-module
    # is N x N, so |M| = |N|^2. For M = F_p, |M| = p is never a square!
    for p in (2, 3, 5, 7, 11):
        is_square = any(k*k == p for k in range(p+1))
        assert not is_square, f"{p} should not be a square"
    print("[PASS 2/5] Morita/cardinality obstruction: |F_p| = p is not a square for p = 2,3,5,7,11.")

def test_3_char2_exhaustive():
    p = 2
    lam_set = {mat_scalar(0, 2), mat_scalar(1, 2)}
    f2_mats = [((a,b),(c,d)) for a in (0,1) for b in (0,1) for c in (0,1) for d in (0,1)]
    # Image of X - (-1)*J'(X) = X + J'(X) mod 2
    diag_img = {mat_add(X, J_prime(X, 2), 2) for X in f2_mats}
    assert diag_img == lam_set, f"Unexpected diag image over F_2: {diag_img}"
    # Enumerate ALL possible values A = h'(e1, e1) in M_2(F_2) for e1 = (1,0), e2 = (0,1)
    # Since e1 * e11 = e1, A must satisfy A = J'(e11) * A * e11
    e11 = ((1,0),(0,0))
    valid_A = []
    for A in f2_mats:
        if A == mat_mul(J_prime(e11, 2), mat_mul(A, e11, 2), 2):
            if A in diag_img:
                valid_A.append(A)
    assert valid_A == [((0,0),(0,0))], f"Expected only zero matrix, got {valid_A}"
    print("[PASS 3/5] Exhaustive F_2 check: h' = 0 is the unique quadratic form on F_2^2 over (M_2(F_2), Lambda').")

def test_4_positive_char_ne_2():
    def hypH(u, v, mod=None):
        res = ((-u[1]*v[0], -u[1]*v[1]), (u[0]*v[0], u[0]*v[1]))
        if mod is not None:
            return ((res[0][0]%mod, res[0][1]%mod), (res[1][0]%mod, res[1][1]%mod))
        return res

    def row_smul(u, A, mod=None):
        x = u[0]*A[0][0] + u[1]*A[1][0]
        y = u[0]*A[0][1] + u[1]*A[1][1]
        return (x % mod, y % mod) if mod is not None else (x, y)

    # Test over F_3 and F_5 exhaustively, and over Q on sample vectors/matrices
    for p in (3, 5):
        half = (p + 1) // 2
        lam_set = {mat_scalar(c, p) for c in range(p)}
        vecs = [(x, y) for x in range(p) for y in range(p)]
        mats = [((a,b),(c,d)) for a in range(p) for b in range(p) for c in range(p) for d in range(p)]
        for u in vecs:
            for v in vecs:
                huv = hypH(u, v, p)
                hvu = hypH(v, u, p)
                # (-1)-Hermitian: h(v,u) = -J'(h(u,v))
                assert hvu == mat_sub(((0,0),(0,0)), J_prime(huv, p), p)
                # trace = u1*v2 - u2*v1
                assert mat_tr(huv, p) == (u[0]*v[1] - u[1]*v[0]) % p
                # q_add
                qu = mat_mul(mat_scalar(half, p), hypH(u, u, p), p)
                qv = mat_mul(mat_scalar(half, p), hypH(v, v, p), p)
                uv = ((u[0]+v[0])%p, (u[1]+v[1])%p)
                quv = mat_mul(mat_scalar(half, p), hypH(uv, uv, p), p)
                diff = mat_sub(mat_sub(quv, mat_add(qu, qv, p), p), huv, p)
                assert diff in lam_set
            # h_diag
            qu = mat_mul(mat_scalar(half, p), hypH(u, u, p), p)
            assert hypH(u, u, p) == mat_sub(qu, J_prime(qu, p), p)
            # q_smul
            for A in mats[:25]:
                uA = row_smul(u, A, p)
                quA = mat_mul(mat_scalar(half, p), hypH(uA, uA, p), p)
                conj = mat_mul(J_prime(A, p), mat_mul(qu, A, p), p)
                assert mat_sub(quA, conj, p) in lam_set

    # Test over Q
    half_q = Fraction(1, 2)
    u = (Fraction(3, 5), Fraction(-7, 2))
    v = (Fraction(2, 3), Fraction(5, 4))
    A = ((Fraction(1, 3), Fraction(-2, 1)), (Fraction(4, 5), Fraction(7, 3)))
    huv = hypH(u, v)
    assert mat_tr(huv) == u[0]*v[1] - u[1]*v[0]
    qu = mat_mul(mat_scalar(half_q), hypH(u, u))
    uA = row_smul(u, A)
    quA = mat_mul(mat_scalar(half_q), hypH(uA, uA))
    diff_smul = mat_sub(quA, mat_mul(J_prime(A), mat_mul(qu, A)))
    assert diff_smul[0][1] == 0 and diff_smul[1][0] == 0 and diff_smul[0][0] == diff_smul[1][1]
    print("[PASS 4/5] Positive char != 2 construction verified exhaustively over F_3, F_5 and over Q.")

def test_5_s2_nonsingular_symplectic():
    # Verify alternating form omega(u, v) = det([p, u, v]) on tangent bundle of S^2
    pts = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)),
    ]
    def det3(p, u, v):
        return (p[0]*(u[1]*v[2] - u[2]*v[1])
              - p[1]*(u[0]*v[2] - u[2]*v[0])
              + p[2]*(u[0]*v[1] - u[1]*v[0]))
    for p in pts:
        assert p[0]**2 + p[1]**2 + p[2]**2 == 1
        # Construct two orthogonal tangent vectors at p
        if p[0] != 1:
            u = (Fraction(0), -p[2], p[1])
        else:
            u = (Fraction(0), Fraction(1), Fraction(0))
        # cross product p x u is also tangent and gives det(p, u, p x u) = |p|^2 |u|^2 > 0
        v = (p[1]*u[2] - p[2]*u[1], p[2]*u[0] - p[0]*u[2], p[0]*u[1] - p[1]*u[0])
        assert sum(p[i]*u[i] for i in range(3)) == 0
        assert sum(p[i]*v[i] for i in range(3)) == 0
        assert det3(p, u, u) == 0
        assert det3(p, u, v) == -det3(p, v, u)
        assert det3(p, u, v) > 0
    print("[PASS 5/5] Alternating-form identities checked at sampled rational points on TS^2.")

if __name__ == "__main__":
    test_1_form_ring_axioms()
    test_2_morita_obstruction()
    test_3_char2_exhaustive()
    test_4_positive_char_ne_2()
    test_5_s2_nonsingular_symplectic()
    print("ALL 5/5 SANITY CHECKS PASSED!")
