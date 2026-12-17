"""Exact arithmetic regression for Eisenstein profiles and auxiliary swapping."""
from itertools import product
from math import prod
from fractions import Fraction
import random


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def power(a, n):
    b = [1]
    for _ in range(n):
        b = mul(a, b)
    return b


def val(a, x):
    b = 0
    for z in reversed(a):
        b = b*x+z
    return b


def nlog9(n):
    k = 0
    while 9**k < n:
        k += 1
    return k


def make(k, rng):
    D = 9**k
    J = k-1-nlog9(2*k)
    a = [0]*(2*k-1)
    a[-1] = 1
    count = []
    for j in range(1, J+1):
        cap = D//(2*k*9**j)
        resid = 2 if j == 1 else 0
        choices = 1+(cap-resid)//4
        assert 8*choices*2*k*9**j >= D
        count.append(choices)
        a[2*j] = resid+4*rng.randrange(choices)
    a[0] = D-val(a,3)
    assert a[0] > 0 and a[0] % 4 == 2
    assert a[-1] == 1 and all(c % 2 == 0 for c in a[:-1])
    assert val(a,3) == D and prod(count) > 0
    return a


def poly_gcd_degree(a, b):
    a, b = list(map(Fraction, a)), list(map(Fraction, b))
    while b:
        while len(a) >= len(b):
            r = a[-1]/b[-1]
            shift = len(a)-len(b)
            for i, x in enumerate(b):
                a[shift+i] -= r*x
            while a and a[-1] == 0:
                a.pop()
        a,b = b,a
    return len(a)-1


def main():
    rng = random.Random(20261217)
    n = expanded = gcd_checks = 0
    for k in range(3,81):
        D = 9**k
        for _ in range(10):
            p, q = make(k,rng), make(k,rng)
            if p == q:
                continue
            n += 1
            if k <= 12:
                assert poly_gcd_degree(p,q) == 0
                gcd_checks += 1
            for a,b in product(range(1,4), repeat=2):
                A = [c*D**max(0,b-a) for c in power(p,a)]
                B = [c*D**max(0,a-b) for c in power(q,b)]
                assert val(A,3) == val(B,3) == D**max(a,b)
                if k <= 18:
                    assert mul(A,B) == mul(B,A)
                    expanded += 1
                assert val(A,3) % D**a == val(B,3) % D**b == 0
    print(f"{n} distinct exact profile pairs, {9*n} dimension checks, {expanded} expanded swaps, {gcd_checks} polynomial gcds")


if __name__ == "__main__":
    main()

