import os
import sys

def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def luc(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def gen_fib(a, b, n):
    if n == 0:
        return 0
    if n == 1:
        return a
    if n == 2:
        return b
    x, y = a, b
    for _ in range(3, n + 1):
        x, y = y, x + y
    return y

import math

def star_gcds(a, b, l, m, n):
    k = l - 1
    a1 = gen_fib(a, b, m + k) * gen_fib(a, b, n - 2 * k)
    a2 = gen_fib(a, b, m) * gen_fib(a, b, n)
    a3 = gen_fib(a, b, m + 2 * k) * gen_fib(a, b, n - k)
    b1 = gen_fib(a, b, m) * gen_fib(a, b, n - k)
    b2 = gen_fib(a, b, m + 2 * k) * gen_fib(a, b, n - 2 * k)
    b3 = gen_fib(a, b, m + k) * gen_fib(a, b, n)
    return math.gcd(a1, math.gcd(a2, a3)), math.gcd(b1, math.gcd(b2, b3))

def has_gcd_prop(a, b, l, m, n):
    gA, gB = star_gcds(a, b, l, m, n)
    return gA == gB

def conj13_cond(a, b, l, m, n, Q):
    d = math.gcd(a, b)
    ap, bp = a // d, b // d
    for i in range(2 * (l - 1) + 1):
        g = math.gcd(gen_fib(ap, bp, m + i), math.gcd(gen_fib(ap, bp, n - i), Q))
        if g == Q:
            return False
    return True

def endpoint_cond(a, b, l, m, n, Q):
    d = math.gcd(a, b)
    ap, bp = a // d, b // d
    k2 = 2 * (l - 1)
    g0 = math.gcd(gen_fib(ap, bp, m), math.gcd(gen_fib(ap, bp, n), Q))
    g1 = math.gcd(gen_fib(ap, bp, m + k2), math.gcd(gen_fib(ap, bp, n - k2), Q))
    return (g0 != Q) and (g1 != Q)

def test_literal_conjecture13_refutation():
    # For every l in 2..15 and Q in 1..40, verify our constructive counterexample
    for l in range(2, 16):
        k = l - 1
        for Q in range(1, 41):
            if Q == 1:
                m, n = 1, 2 * l - 1
            else:
                p = 1
                while fib(p) % Q != 0:
                    p += 1
                r = l * p
                m, n = r - k, r + k
            assert has_gcd_prop(1, 1, l, m, n), f"Failed GCD prop at l={l}, Q={Q}"
            assert not conj13_cond(1, 1, l, m, n, Q), f"Cond unexpectedly held at l={l}, Q={Q}"
    print("[PASS] Literal Conjecture 13 refuted for all l in 2..15 and Q in 1..40")

def test_l7_endpoint_refutation():
    # Three witnesses at l=7: (1,1,12,24), (1,1,12,36), (1,3,18,18)
    assert has_gcd_prop(1, 1, 7, 12, 24)
    assert not has_gcd_prop(1, 1, 7, 12, 36)
    assert not has_gcd_prop(1, 3, 7, 18, 18)
    # Check Table 5 Q=18 fails at (1,1,12,24)
    assert not endpoint_cond(1, 1, 7, 12, 24, 18)
    # Check no Q in 1..100000 works at l=7
    for Q in range(1, 100001):
        ok1 = endpoint_cond(1, 1, 7, 12, 24, Q)
        ok2 = not endpoint_cond(1, 1, 7, 12, 36, Q)
        ok3 = not endpoint_cond(1, 3, 7, 18, 18, Q)
        assert not (ok1 and ok2 and ok3), f"Unexpected Q={Q} at l=7"
    print("[PASS] Endpoint-amended l=7 refuted for all Q >= 1 (checked 1..100000)")

def test_table5_discrepancies():
    # l=10: Q=76^2=5776 fails at (1,1,9,18)? Let's check Table 5 entries
    # l=3 (Q=9), l=4 (Q=16), l=5 (Q=49), l=6 (Q=121), l=8 (Q=841), l=9 (Q=2209), l=12 (Q=199^2)
    odd_prime_l = [(3, 3), (5, 7), (6, 11), (8, 29), (9, 47), (12, 199)]
    for l, p in odd_prime_l:
        assert luc(l - 1) == p
        Q = p * p
        for a in range(1, 6):
            for b in range(1, 6):
                for m in range(1, 20):
                    for n in range(2 * (l - 1) + 1, 2 * (l - 1) + 20):
                        assert endpoint_cond(a, b, l, m, n, Q) == has_gcd_prop(a, b, l, m, n), \
                            f"Mismatch at l={l}, a={a}, b={b}, m={m}, n={n}"
    # l=4, Q=16
    for a in range(1, 10):
        for b in range(1, 10):
            for m in range(1, 25):
                for n in range(7, 30):
                    assert endpoint_cond(a, b, 4, m, n, 16) == has_gcd_prop(a, b, 4, m, n), \
                        f"Mismatch at l=4, a={a}, b={b}, m={m}, n={n}"
    print("[PASS] Endpoint classifications verified for l in {3, 4, 5, 6, 8, 9, 12}")

if __name__ == "__main__":
    test_literal_conjecture13_refutation()
    test_l7_endpoint_refutation()
    test_table5_discrepancies()
    print("ALL VERIFICATION CHECKS PASSED.")
