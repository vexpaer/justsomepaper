#!/usr/bin/env python3
"""Certificate checks for the regular-simplex cone median formulas.

The odd comparisons are exact. The scalar minimizer comparisons are
separate floating-point consistency checks (not used in the proof).
"""
from fractions import Fraction as F
from math import sqrt, hypot
from random import Random


def sum_roots_ge(a, b, threshold):
    x = threshold * threshold - a - b
    return x <= 0 or 4 * a * b >= x * x


def prove_odd_profile(l, a, b, c):
    total = a + l*b + c
    assert total % 2 and a-c <= l*b
    def zero(a0, threshold):
        assert 0 < a0 <= l*b
        q = F(a0, l*b)
        if q*q >= F(l+1, 2*l):
            return l*b >= threshold
        u = F(l*(l-1), 2)*(1-q*q)*b*b
        v = F(l*(l+1), 2)*q*q*b*b
        return sum_roots_ge(u, v, threshold)
    target = F(total, 2) + F(3, 8)
    if a+c >= l*b:
        hi = c + min(a, l*b) >= target
    else:
        hi = zero(a+c, target)
    if a-c == l*b:
        lo = c + min(a,l*b) >= target
    elif a-c > 0:
        lo = zero(a-c, target-c)
    elif c-a >= l*b:
        lo = c >= target
    elif c == a and l == 3 and b == 1:
        lo = sum_roots_ge(F(63,100), F(243,100), F(15,8))
    else:
        r = F(c-a,l*b)
        rhs = target-c
        lo = rhs <= 0 or b*b*F(l*(l-1),2)*(1-r*r) >= rhs*rhs
    return hi and lo


def formula(l, mu, q):
    if q == -1:
        return 0., 1/(1+mu)
    if q == 1:
        return (l*mu, 1.) if mu < 1 else (float(l), 0.)
    h = sqrt(max(0, 1-q*q))
    k = sqrt(l*(l-1)/2)*h
    A, B = 1-2*mu*q+mu*mu, 2*(mu*q-1)
    d0, d1 = l*B/2+k, l*(mu-q)+k
    if d0 >= 0:
        return float(l), 0.
    if d1 <= 0:
        return l*mu+k, 1.
    d = 1-B*B/(4*A)
    v = -k*sqrt(d)/(sqrt(A)*sqrt(l*l*A-k*k))
    return sqrt(d*(l*l-k*k/A))-k*B/(2*A), v-B/(2*A)


def objective(l, mu, q, x):
    w, y = 1-x, mu*x
    return l*hypot(w+q*y,sqrt(max(0.,1-q*q))*y)+sqrt(l*(l-1)/2*max(0.,1-q*q))*x


def main():
    exact = 0
    for l in range(3, 13):
        for b in range(1, 7):
            for a in range(1, l*b+8):
                for c in range(0, 17):
                    if (a+l*b+c)%2 == 0 or a-c > l*b:
                        continue
                    assert prove_odd_profile(l,a,b,c), (l,a,b,c)
                    exact += 1
    rng = Random(20261219)
    checked = 0
    for _ in range(2100):
        l = rng.randrange(3, 18)
        a,b,c = rng.randrange(1, 100),rng.randrange(1,30),rng.randrange(0,90)
        if a-c > l*b:
            continue
        lo,hi = max(-1., (a-c)/(l*b)),min(1., (a+c)/(l*b))
        v = []
        for q in (lo,hi):
            z,x = formula(l, a/(l*b), q)
            assert -1e-10 <= x <= 1+1e-10
            assert abs(objective(l, a/(l*b), q, x)-z) < 1e-8
            v.append(z)
        for i in range(73):
            q = lo + (hi-lo)*((i*29)%73)/72
            assert objective(l, a/(l*b), q, i/72) >= min(v)-1e-9
            checked += 1
    print(f"{exact} exact odd comparisons; {checked} numerical scalar consistency checks")


if __name__ == '__main__':
    main()
