#!/usr/bin/env python3
"""Independent finite checks of Kimberling–Moses Conjecture 6."""
import sys


def generate_complementary(h: int, k: int, c: int, num_a: int):
    """
    Independently compute the strictly increasing complementary sequences
    (a_n)_{n >= 0} and (b_m)_{m >= 0} satisfying a_n = b_{h*n} + b_{k*h*n} + c
    and b_0 = 1, using the greedy mex construction (no closed-form formulas used).
    """
    a = []
    b = [1]
    used = {1}
    mex = 2

    def advance_mex():
        nonlocal mex
        while mex in used:
            mex += 1

    def ensure_b(idx: int):
        while len(b) <= idx:
            advance_mex()
            b.append(mex)
            used.add(mex)

    for n in range(num_a):
        ensure_b(k * h * n)
        val = b[h * n] + b[k * h * n] + c
        assert val not in used, f"Collision at n={n}, val={val}"
        if a:
            assert val > a[-1], f"Non-monotonic a at n={n}"
        a.append(val)
        used.add(val)

    # Extend b up to max(a) so we can check complementarity on [1, max_val]
    max_val = a[-1]
    while True:
        advance_mex()
        if mex > max_val:
            break
        b.append(mex)
        used.add(mex)

    # Verify strict complementarity on {1, ..., max_val}
    set_a = set(a)
    set_b = set(b)
    assert set_a.isdisjoint(set_b), "a and b are not disjoint"
    assert set_a | set_b == set(range(1, max_val + 1)), "a U b != {1, ..., max_val}"
    return a, b


def verify_conjecture_6():
    print("=== Verifying Conjecture 6 across all (h, k) in {2..8} x {2..8} ===")
    pairs_tested = 0
    special_x2_cases = []

    for h in range(2, 9):
        for k in range(2, 9):
            S = h * (k + 1) + 1
            M = (k + 1) * S
            P = h * (k + 1) * (k + 1)
            assert M == P + (k + 1)
            assert P == (k + 2) * h * k + h

            # Generate enough terms to cover at least 4 full periods of a and b
            num_a = max(4 * (k + 1) + 5, 25)
            a, b = generate_complementary(h, k, 0, num_a)
            assert len(b) > 2 * P + 5, f"Need more b terms for ({h},{k})"

            # 1. Initial terms
            assert a[0] == 2
            for j in range(1, k + 1):
                assert a[j] == j * h * (k + 1) + j + 3 == j * S + 3

            # 2. Periodicity & recurrence for a
            for n in range(len(a) - (k + 1)):
                assert a[n + k + 1] == a[n] + M
            for n in range(k + 2, len(a)):
                assert a[n] == a[n - 1] + a[n - k - 1] - a[n - k - 2]

            # 3. True congruence characterization mod M
            a_set = set(a)
            res_set = set(a[: k + 1])
            for x in range(1, a[-1] + 1):
                assert (x in a_set) == ((x % M) in res_set)

            # 4. Periodicity & recurrence for b with true lag P
            for m in range(len(b) - P):
                assert b[m + P] == b[m] + M
            for m in range(P + 1, len(b)):
                assert b[m] == b[m - 1] + b[m - P] - b[m - P - 1]

            # 5. Printed modulus M_conj = (k + 1) * (2k + h + 1)
            M_conj = (k + 1) * (2 * k + h + 1)
            if h == 2:
                assert M_conj == M
            else:
                assert M_conj < M
                x1 = a[0] + M_conj
                if x1 not in a_set:
                    pass  # direct counterexample x1
                else:
                    # Must be the special case (h - 2) * k == h, i.e., (3, 3) or (4, 2)
                    assert (h - 2) * k == h
                    assert x1 == a[k]
                    x2 = a[0] + 2 * M_conj
                    assert x2 not in a_set
                    assert x2 % M == a[k - 1] + 1
                    special_x2_cases.append((h, k, M_conj, M, x1, x2))

            # 6. Printed lag m_conj = (k + 2)*h*k + h - 5 = P - 5 fails at m = P + 1
            m_conj = (k + 2) * h * k + h - 5
            assert m_conj == P - 5
            m = P + 1
            lhs = b[m]
            rhs = b[m - 1] + b[m - m_conj] - b[m - m_conj - 1]
            assert b[m] - b[m - 1] == 2
            assert b[6] - b[5] == 1
            assert lhs == M + 3 and rhs == M + 2 and lhs != rhs

            pairs_tested += 1

    print(f"  PASS: {pairs_tested}/49 (h, k) pairs verified completely.")
    print(f"  Special x2 = a_0 + 2*M_conj pairs detected: {[(h, k) for (h, k, *_) in special_x2_cases]}")
    assert [(h, k) for (h, k, *_) in special_x2_cases] == [(3, 3), (4, 2)]



if __name__ == '__main__':
    verify_conjecture_6()
