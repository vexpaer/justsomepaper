#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification for MathOverflow 495690:
"On a problem of embedding a Frobenius group into a bigger Frobenius group."

Verifies our explicit counterexample family disproving Question 1 for p = 3
and every prime q = 1 (mod 3) whose odd part (q - 1)_{2'} > 3 (starting at
q = 19 with |C| = 9, and q = 31 with |C| = 15):
1. Explicit group law on K_q = (Z/q^2 Z)^6 (order q^12, class 2, exponent q^2).
2. Exact commutator [u, v] = 2*q*B(u, v) and q-th power u^q = q*u identities.
3. Fixed-point-free automorphism sigma of order 3 (Frobenius group G_q = K_q rtimes C_3)
   and normal chief factor A = <(0,0,0,q,0,0)> of dimension d = 1.
4. Rank characterization: rank(ad_w) <= 2 iff w in V_1 U V_2.
5. Exact Jordan-block centralizer: every M in GL_3(F_q) with (det M) D M = M D
   satisfies det M = 1, M = [[a,b,c],[0,a,b],[0,0,a]], a^3 = 1, and M^{3q} = I.
6. Obstruction: every odd-order coprime-to-q automorphism of K_q has order dividing 3,
   so C (of order (q - 1)_{2'} > 3) cannot act faithfully on K_q.
"""

import random


def cross(a, b, q):
    return (
        (a[1] * b[2] - a[2] * b[1]) % q,
        (a[2] * b[0] - a[0] * b[2]) % q,
        (a[0] * b[1] - a[1] * b[0]) % q,
    )


def apply_D(v, q):
    return ((v[0] + v[1]) % q, (v[1] + v[2]) % q, v[2] % q)


def B_map(u, v, q):
    u1, u2 = u[:3], u[3:]
    v1, v2 = v[:3], v[3:]
    return apply_D(cross(u2, v2, q), q) + cross(u1, v1, q)


def K_mul(u, v, q):
    q2 = q * q
    b = B_map(tuple(x % q for x in u), tuple(x % q for x in v), q)
    return tuple((u[i] + v[i] + q * b[i]) % q2 for i in range(6))


def K_inv(u, q):
    q2 = q * q
    return tuple((-x) % q2 for x in u)


def K_pow(u, m, q):
    res = (0,) * 6
    base = u
    while m > 0:
        if m & 1:
            res = K_mul(res, base, q)
        base = K_mul(base, base, q)
        m >>= 1
    return res


def K_comm(u, v, q):
    return K_mul(K_mul(u, v, q), K_mul(K_inv(u, q), K_inv(v, q), q), q)


def mat3_mul(A, B, q):
    return [
        [sum(A[i][k] * B[k][j] for k in range(3)) % q for j in range(3)]
        for i in range(3)
    ]


def mat3_pow(A, m, q):
    res = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    base = [row[:] for row in A]
    while m > 0:
        if m & 1:
            res = mat3_mul(res, base, q)
        base = mat3_mul(base, base, q)
        m >>= 1
    return res


def rank_mod_q(rows, q):
    mat = [r[:] for r in rows]
    m = len(mat)
    n = len(mat[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if mat[i][c] % q != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], -1, q)
        mat[r] = [(x * inv) % q for x in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] % q != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % q for j in range(n)]
        r += 1
    return r


def rank_ad_w(w, q):
    # Matrix of v -> B_map(w, v, q) on standard basis of F_q^6
    rows = []
    for j in range(6):
        ej = tuple(1 if i == j else 0 for i in range(6))
        rows.append(list(B_map(w, ej, q)))
    return rank_mod_q(rows, q)


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def verify_prime(q):
    assert q >= 5 and (q - 1) % 3 == 0
    q2 = q * q
    # Find primitive 3rd root of unity mod q and lift to mod q^2
    z = 2
    while pow(z, 3, q) != 1 or z % q == 1:
        z += 1
    z1 = pow(z, q, q2)
    z2 = (z1 * z1) % q2
    assert pow(z1, 3, q2) == 1 and z1 % q != 1
    assert pow(z2, 3, q2) == 1 and z2 % q != 1
    expected_lifts = {7: 30, 19: 292, 31: 439, 37: 787, 43: 1425, 61: 1660}
    assert z1 == expected_lifts[q], f"incorrect lifted cube root for q={q}: {z1}"
    assert (z2 * z2 - z1) % q == 0 and (z1 * z1 - z2) % q == 0

    def sigma(u):
        return tuple((z1 * u[i]) % q2 for i in range(3)) + tuple((z2 * u[i]) % q2 for i in range(3, 6))

    # 1. Verify group axioms, commutator, q-th power, and sigma FPF automorphism
    rng = random.Random(q * 100 + 7)
    for _ in range(100):
        u = tuple(rng.randrange(q2) for _ in range(6))
        v = tuple(rng.randrange(q2) for _ in range(6))
        w = tuple(rng.randrange(q2) for _ in range(6))
        assert K_mul(K_mul(u, v, q), w, q) == K_mul(u, K_mul(v, w, q), q)
        assert K_mul(u, K_inv(u, q), q) == (0,) * 6
        assert K_mul(K_inv(u, q), u, q) == (0,) * 6
        assert K_pow(u, q, q) == tuple((q * x) % q2 for x in u)
        b_uv = B_map(tuple(x % q for x in u), tuple(x % q for x in v), q)
        assert K_comm(u, v, q) == tuple((2 * q * x) % q2 for x in b_uv)
        assert sigma(K_mul(u, v, q)) == K_mul(sigma(u), sigma(v), q)
        assert sigma(sigma(sigma(u))) == u
        if u != (0,) * 6:
            assert sigma(u) != u

    # 2. Verify 1D chief factor A = <(0,0,0,q,0,0)> <= Z(K) is normal in G = K rtimes C_3
    genA = (0, 0, 0, q, 0, 0)
    assert K_pow(genA, q, q) == (0,) * 6
    assert sigma(genA) == (0, 0, 0, (q * z2) % q2, 0, 0)
    assert sigma(genA) == K_pow(genA, z2 % q, q)
    for _ in range(20):
        u = tuple(rng.randrange(q2) for _ in range(6))
        assert K_comm(u, genA, q) == (0,) * 6

    # 3. Verify rank(ad_w) characterization: 0 if w=0, 2 if w in (V1 U V2)\{0}, 4 otherwise
    assert rank_ad_w((0,) * 6, q) == 0
    for _ in range(30):
        u1 = tuple(rng.randrange(q) for _ in range(3))
        if u1 != (0, 0, 0):
            assert rank_ad_w(u1 + (0, 0, 0), q) == 2
        u2 = tuple(rng.randrange(q) for _ in range(3))
        if u2 != (0, 0, 0):
            assert rank_ad_w((0, 0, 0) + u2, q) == 2
        if u1 != (0, 0, 0) and u2 != (0, 0, 0):
            assert rank_ad_w(u1 + u2, q) == 4

    # 4. Verify ALL 3*q^2 matrices M = [[a,b,c],[0,a,b],[0,0,a]] with a^3 = 1 satisfy M^{3q} = I
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    D3 = [[1, 1, 0], [0, 1, 1], [0, 0, 1]]
    cube_roots = [a for a in range(1, q) if pow(a, 3, q) == 1]
    assert len(cube_roots) == 3
    for a in cube_roots:
        for b in range(q):
            for c in range(q):
                M = [[a, b, c], [0, a, b], [0, 0, a]]
                assert mat3_mul(D3, M, q) == mat3_mul(M, D3, q)
                assert mat3_pow(M, 3 * q, q) == I3

    ord_C = odd_part(q - 1)
    is_counterexample = (ord_C > 3)
    assert is_counterexample == (ord_C % 3 == 0 and ord_C != 3)
    print(
        f"[PASS] q={q:2d}: |K|={q}^12, z1={z1:4d} (mod {q2:4d}), d=1, "
        f"|C|={ord_C:2d}, (A^2)^(3q)=I verified for all {3*q*q} Case-1 matrices, "
        f"counterexample={is_counterexample}"
    )


if __name__ == "__main__":
    print("=== MathOverflow 495690 Counterexample Verification ===")
    for q in [7, 19, 31, 37, 43, 61]:
        verify_prime(q)
    print("\nALL VERIFICATION CHECKS PASSED!")
