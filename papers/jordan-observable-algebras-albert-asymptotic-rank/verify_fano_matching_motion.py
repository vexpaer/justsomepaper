#!/usr/bin/env python3
"""Exact arithmetic checks for the matching-edge comparison in the Fano cone."""
from fractions import Fraction as F
from itertools import combinations


class Q:
    """Real quadratic numbers a+b*sqrt(2)."""

    def __init__(self, a=0, b=0):
        self.a, self.b = (a.a, a.b) if isinstance(a, Q) else (F(a), F(b))

    def __add__(self, other):
        o = Q(other)
        return Q(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, other):
        return self + -Q(other)

    def __rsub__(self, other):
        return Q(other) + -self

    def __mul__(self, other):
        o = Q(other)
        return Q(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __eq__(self, other):
        o = Q(other)
        return self.a == o.a and self.b == o.b

    def __ge__(self, other):
        a, b = (self - other).a, (self - other).b
        if a >= 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        return a*a >= 2*b*b if a > 0 else 2*b*b >= a*a


n = 7
shifts = (0, 1, 3)
N = [[int((j-i) % n in shifts) for j in range(n)] for i in range(n)]
for i in range(n):
    for j in range(n):
        assert sum(x*y for x,y in zip(N[i], N[j])) == 1 + 2*(i == j)
line = {}
for i,j in combinations(range(n),2):
    line[i,j] = line[j,i] = next(k for k in range(n) if N[i][k] and N[j][k])
flats = []
for i,j,k in combinations(range(n),3):
    ls = {line[i,j],line[i,k],line[j,k]}
    if len(ls) == 3:
        flats.append({(v,w) for v in (i,j,k) for w in ls if N[v][w]})
edges = [(i,j) for i in range(n) for j in range(n) if N[i][j]]
for e,f in combinations(edges,2):
    assert any(e in cs and f in cs for cs in flats)

half = F(1,2)
one_sqrt = Q(0, half)
sqrt = Q(0, 1)
M1 = one_sqrt
phase_a = phase_b = failed = 0
for k in range(1024, 2049):
    # Rational parametrization of a*a+a*b+b*b=1, with b=t*(1-a).
    t = F(k,1024)
    den = 1-t+t*t
    a,b = (t*t-1)/den, t*(2-t)/den
    assert a*a+a*b+b*b == 1
    if a < b:
        continue
    M, fw = (1+3*a*b)/2, 1-(1+3*a*b)/2-3*b*b/2
    rv = -1+3*b*b/2
    assert M+2*fw == F(3,2)-3*(b*b+a*b/2)
    if not sqrt >= M+2*fw:
        failed += 1
        continue
    if M1 >= M:
        x = (sqrt*M-1)*half
        lam = Q()
        phase_a += 1
    else:
        x = Q()
        # 1/(1-1/sqrt(2)) = 2+sqrt(2).
        lam = (M-M1)*Q(2,1)
        phase_b += 1
    y = -half-2*x
    assert Q() >= x and Q() >= y
    A = [Q(1),x,y,x,x,y,x]
    C = [sum(A[(j-k)%n] for k in shifts)*one_sqrt for j in range(n)]
    assert sum(A) == 0 and sum(C) == 0
    for j in range(n):
        simplex = 1 if j == 0 else -F(1,6)
        aa = (1-lam)*A[j]+lam*simplex
        cc = (1-lam)*C[j]+lam*simplex
        aa_bound = 1 if j == 0 else (-half-3*a*b/2 if j in (2,5) else -half)
        cc_bound = M if j == 0 else (fw if j in (1,3) else rv if j in (4,6) else -1)
        assert aa >= aa_bound and cc >= cc_bound
        if j == 0:
            assert aa == 1 and cc == M
assert min(phase_a,phase_b,failed) > 0
print(f"PASS {len(flats)} apartments, {len(edges)*(len(edges)-1)//2} edge pairs; "
      f"{failed} exact obstructions, {phase_a}+{phase_b} exact comparison matrices")
