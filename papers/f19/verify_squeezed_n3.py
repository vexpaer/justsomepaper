"""Exact rational certificate for the Wigner L1 norm of |3>."""
from fractions import Fraction as F
from math import factorial


def laguerre(t):
    return 1 - 6*t + 6*t*t - F(4, 3)*t**3


def lower_exp(t):
    return sum((-t)**k / factorial(k) for k in range(20))


def upper_exp(t):
    return sum((-t)**k / factorial(k) for k in range(21))


intervals = [(F(a, 10000), F(a+1, 10000)) for a in (2078, 11471, 31449)]
values = []
for a, b in intervals:
    assert laguerre(a) * laguerre(b) < 0
    # At a root t the primitive e^(-t) (1+2t-2t^2+4t^3/3)
    # equals e^(-t) (2 - 4t + 4t^2).
    lo = (2 - 4*b + 4*a*a) * lower_exp(b)
    hi = (2 - 4*a + 4*b*b) * upper_exp(a)
    assert 0 < lo < hi
    values.append((lo, hi))

upper_norm = 2*(values[0][1] - values[1][0] + values[2][1]) - 1
assert upper_norm < F(397, 200) < F(81, 128)*F(223, 71)
print("Exact certificate: |W_3|_1 < 397/200 < 81*pi/128.")
