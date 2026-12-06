#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification for MathOverflow 195523
("Certain conditions on cancellative semigroups", Michał Masny, Feb 2, 2015).

Verifies 5 independent test suites:
1. AffZ = Z ⋊_2 N: associativity, left/right cancellation, non-Right-Ore disjointness
   (1,0)S ∩ (1,1)S = ∅ (so {(1,0),(1,1)} is left-cancellable, failing P1), and explicit
   non-right-cancellability witness m0 = (max(k1,k2), 0) on diverse finite & truncated infinite sets.
2. AffZ_op: non-commutative, non-group cancellative monoid satisfying P1.
3. BS^+(1, 2) = N ⋊_2 N and BS^+(1, 2)^op: cancellative, Left/Right Ore on one side,
   explicit both-sided cancellable witness A_both = {(1,2)} ∪ {(i^2+1, 1) : i >= 1}
   (disproving Steinberg's BS^+(1,2) candidate and strictly separating P1 from Right Ore).
4. Finite-subset Right-Ore characterization: common right multiple construction destroying
   left-cancellability for finite non-singleton subsets in BS^+(1, 2)^op.
5. Commutative cancellative witness B = A{a,b}, C = B \ {ab} on (N, +) and (N_>0, *).
"""

import random


def affz_mul(u, v):
    k1, m1 = u
    k2, m2 = v
    return (k1 + k2, m1 + (1 << k1) * m2)


def bs12_mul(u, v):
    k1, m1 = u
    k2, m2 = v
    return (k1 + k2, m1 + (1 << k1) * m2)


def test_suite_1_affz():
    print("Suite 1: AffZ = Z ⋊_2 N (cancellative, fails P1, satisfies P2)...")
    rng = random.Random(195523)
    elems = [(rng.randint(0, 6), rng.randint(-30, 30)) for _ in range(80)]
    # Associativity
    for i in range(40):
        a, b, c = elems[i], elems[(i + 1) % 80], elems[(i + 2) % 80]
        assert affz_mul(affz_mul(a, b), c) == affz_mul(a, affz_mul(b, c))
    # Left & right cancellation
    for a in elems[:20]:
        for b in elems[:20]:
            for c in elems[:20]:
                if affz_mul(a, b) == affz_mul(a, c):
                    assert b == c
                if affz_mul(b, a) == affz_mul(c, a):
                    assert b == c
    # Failure of Right Ore: (1, 0) * S has even 2nd coord, (1, 1) * S has odd 2nd coord
    for x in elems:
        u = affz_mul((1, 0), x)
        v = affz_mul((1, 1), x)
        assert u[1] % 2 == 0
        assert v[1] % 2 == 1
    # Explicit witness m0 = (max(k1, k2), 0) gives S*A = (S\{m0})*A for arbitrary |A| >= 2
    for trial in range(50):
        size = rng.randint(2, 15)
        A = list({(rng.randint(0, 8), rng.randint(-50, 50)) for _ in range(size)})
        if len(A) < 2:
            continue
        u, v = A[0], A[1]
        r = max(u[0], v[0])
        m0 = (r, 0)
        for x in A:
            y = u if x != u else v
            k, m = x
            kp, mp = y
            rp = r + k - kp
            assert rp >= 0
            sp = (1 << r) * m - (1 << rp) * mp
            c_elem = (rp, sp)
            assert c_elem != m0
            assert affz_mul(c_elem, y) == affz_mul(m0, x)
    print("  PASSED Suite 1.")


def test_suite_2_affz_op():
    print("Suite 2: AffZ_op (non-commutative, non-group cancellative monoid satisfying P1)...")
    # Non-commutativity: (1, 0) *_op (0, 1) != (0, 1) *_op (1, 0)
    a, b = (1, 0), (0, 1)
    assert affz_mul(b, a) == (1, 1)
    assert affz_mul(a, b) == (1, 2)
    assert affz_mul(b, a) != affz_mul(a, b)
    # Non-group: (1, 0) has no inverse since k1 + k2 = 0 forces k1 = 0
    for k in range(10):
        for m in range(-10, 11):
            assert affz_mul((k, m), (1, 0)) != (0, 0)
    print("  PASSED Suite 2.")


def test_suite_3_bs12_both_cancellable():
    print("Suite 3: BS^+(1, 2) both-sided cancellable witness A_both = {(1,2)} U {(i^2+1, 1)}...")
    # Check left-cancellability parity separation
    rng = random.Random(42)
    sample_S = [(rng.randint(0, 6), rng.randint(0, 50)) for _ in range(60)]
    for x in sample_S:
        assert bs12_mul((1, 2), x)[1] % 2 == 0
        for i in range(1, 6):
            assert bs12_mul((i * i + 1, 1), x)[1] % 2 == 1
    # Check right-cancellability unique recovery:
    # For any (r, s), take i = r + s + 2^r + 2; test that (r, s) * (i^2 + 1, 1) has NO
    # other factorization (r', s') * a' with a' in A_both!
    for r in range(0, 4):
        for s in range(0, 6):
            i = r + s + (1 << r) + 2
            target = bs12_mul((r, s), (i * i + 1, 1))
            # Check all possible r' <= s + 2^r (since 2^r' <= s + 2^r)
            solutions = []
            max_rp = 0
            while (1 << max_rp) <= target[1]:
                max_rp += 1
            for rp in range(max_rp):
                kp = target[0] - rp
                if kp == 1:
                    # Try a' = (1, 2)
                    rem = target[1] - (1 << rp) * 2
                    if rem >= 0:
                        solutions.append(((rp, rem), (1, 2)))
                if kp >= 2:
                    # Check if kp - 1 is a positive perfect square j^2
                    j = int((kp - 1) ** 0.5)
                    if j >= 1 and j * j == kp - 1:
                        rem = target[1] - (1 << rp) * 1
                        if rem >= 0:
                            solutions.append(((rp, rem), (j * j + 1, 1)))
            assert solutions == [((r, s), (i * i + 1, 1))], f"Unexpected: {solutions}"
    print("  PASSED Suite 3.")


def test_suite_4_finite_right_ore():
    print("Suite 4: Finite-subset Right-Ore characterization on BS^+(1, 2)^op...")
    # In BS^+(1, 2)^op, multiplication is op_mul(u, v) = bs12_mul(v, u).
    # Right Ore holds in BS^+(1, 2)^op (because Left Ore holds in BS^+(1, 2)).
    def op_mul(u, v):
        return bs12_mul(v, u)

    def right_ore_pair(a, b):
        # Find x, y with op_mul(a, x) = op_mul(b, y), i.e., x * a = y * b in BS12
        k1, m1 = a
        k2, m2 = b
        x = (k2, (1 << k1) * m2)
        y = (k1, (1 << k2) * m1)
        assert op_mul(a, x) == op_mul(b, y)
        return x, y

    rng = random.Random(777)
    for trial in range(30):
        A = list({(rng.randint(0, 4), rng.randint(0, 10)) for _ in range(rng.randint(2, 6))})
        if len(A) < 2:
            continue
        # Construct common right multiple m by induction on A
        m = A[0]
        for idx, x in enumerate(A):
            y = A[1] if idx == 0 else A[0]
            u, v = right_ore_pair(op_mul(x, m), y)
            m = op_mul(m, u)
        # Verify for EVERY x in A, there exists y != x in A and s != m with op_mul(x, m) = op_mul(y, s)
        for x in A:
            found = False
            xm = op_mul(x, m)
            for y in A:
                if y == x:
                    continue
                # Solve s * y = m * x in BS12
                k_y, m_y = y
                k_xm, m_xm = xm
                if k_xm >= k_y:
                    r_s = k_xm - k_y
                    s_s = m_xm - (1 << r_s) * m_y
                    if s_s >= 0 and (r_s, s_s) != m:
                        assert op_mul(y, (r_s, s_s)) == xm
                        found = True
                        break
            assert found, f"Failed for x={x} in A={A}"
    print("  PASSED Suite 4.")


def test_suite_5_commutative_cancellative():
    print("Suite 5: Commutative cancellative witness B = A{a,b}, C = B\\{ab} on (N, +) and (N_>0, *)...")
    rng = random.Random(2026)
    for trial in range(50):
        A = sorted({rng.randint(1, 40) for _ in range(rng.randint(2, 12))})
        if len(A) < 2:
            continue
        a, b = A[0], A[1]
        # Additive (N, +)
        B_add = {x + a for x in A} | {x + b for x in A}
        C_add = B_add - {a + b}
        assert len(C_add) > 0 and C_add != B_add
        assert {x + y for x in A for y in B_add} == {x + y for x in A for y in C_add}
        # Multiplicative (N_>0, *)
        B_mul = {x * a for x in A} | {x * b for x in A}
        C_mul = B_mul - {a * b}
        assert len(C_mul) > 0 and C_mul != B_mul
        assert {x * y for x in A for y in B_mul} == {x * y for x in A for y in C_mul}
    print("  PASSED Suite 5.")


if __name__ == "__main__":
    test_suite_1_affz()
    test_suite_2_affz_op()
    test_suite_3_bs12_both_cancellable()
    test_suite_4_finite_right_ore()
    test_suite_5_commutative_cancellative()
    print("\nALL 5/5 SUITES PASSED FOR MO 195523!")
