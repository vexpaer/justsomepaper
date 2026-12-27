#!/usr/bin/env python3
"""Exact rational interval check of the pure-factor separation theorem."""
from fractions import Fraction as F
from math import factorial


class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, y):
        y = as_i(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + -as_i(y)

    def __rsub__(self, y):
        return as_i(y) - self

    def __mul__(self, y):
        y = as_i(y)
        vals = [x * z for x in (self.lo, self.hi) for z in (y.lo, y.hi)]
        return I(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = as_i(y)
        assert y.lo * y.hi > 0
        return self * I(1 / y.hi, 1 / y.lo)


def as_i(y):
    return y if isinstance(y, I) else I(y)


def mm(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def atanh(r):
    n = 32
    partial = sum(r ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    tail = r ** (2 * n + 1) / ((2 * n + 1) * (1 - r * r))
    return I(partial, partial + tail)


def phi(x):
    x = as_i(x)
    assert 0 < x.lo <= x.hi < 1
    n = 15
    lo = sum(x.lo ** (2 * j + 1) / factorial(2 * j + 1) for j in range(n))
    hi = sum(x.hi ** (2 * j + 1) / factorial(2 * j + 1) for j in range(n))
    hi += 2 * x.hi ** (2 * n + 1) / factorial(2 * n + 1)
    return x / I(lo, hi)


q = atanh(F(13, 35))
h = F(3, 10)
splus, sminus = F(3, 5), F(11, 40)
lam = F(39, 20)
lh = I(splus - sminus) / (2 * q)
identity = [[F(1), F(0)], [F(0), F(1)]]
ax = [[F(-12, 13), F(5, 13)], [F(5, 13), F(12, 13)]]
pp = [[(identity[i][j] + ax[i][j]) / 2 for j in range(2)] for i in range(2)]
pm = [[(identity[i][j] - ax[i][j]) / 2 for j in range(2)] for i in range(2)]
W = [[F(0), F(-1, 2)], [F(-1, 2), F(0)]]
E = mm(mm(pp, W), pp)
F0 = mm(mm(pm, W), pm)
X = mm(mm(pp, W), pm)
base = [[F(23, 80), F(1, 16)], [F(1, 16), F(47, 80)]]
rho = [[base[i][j] - lam * (splus * E[i][j] + sminus * F0[i][j]
                             + lh * (X[i][j] + X[j][i]))
        for j in range(2)] for i in range(2)]
assert rho[0][0].lo > F(34, 100)
det = rho[0][0] * rho[1][1] - rho[0][1] * rho[1][0]
assert det.lo > F(1, 1000)
assert F(1, 16) * (1 - lam / 2) == F(1, 640)
print('Full-rank mixed input: outer determinant > 1/1000; middle entries 1/640.')

even, gplus, gminus = phi(h), phi(q + h) / phi(q), phi(q - h) / phi(q)
B = [[even * (identity[i][j] - lam * (E[i][j] + F0[i][j]))
      - lam * (gplus * X[i][j] + gminus * X[j][i])
      for j in range(2)] for i in range(2)]
# Partial transpose: outer diagonals stay; outer off-diagonals
# appear in the middle block.  Take both orientations independently.
small, large = B[0][1], B[1][0]
if small.lo > large.hi:
    small, large = large, small
mid = even * (1 - lam / 2)
test = (20 * mid + 4 * small + 25 * large) / 29
assert test.lo > F(1003, 1000)
print('Pure-factor Rains directional pairing before normalization > 1003/1000.')

# P diagonal entries .99,1,1,.99 and P_12=.01.  I-P^Gamma
# has zero middle diagonal and outer block .01[[1,-1],[-1,1]].
p = F(1, 100)
assert 0 < B[0][0].lo <= B[0][0].hi < 1 - p
assert 0 < B[1][1].lo <= B[1][1].hi < 1 - p
assert 0 < small.lo < small.hi < 1
assert 0 < large.lo < large.hi < 1
assert ((1 - small) * (1 - large) - (mid - p) * (mid - p)).lo > 0
assert ((1 + small) * (1 + large) - (mid + p) * (mid + p)).lo > 0
print('Exact PPT dual certificate: P^Gamma <= I, and P +/- C K > 0.')
