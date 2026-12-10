#!/usr/bin/env python3
"""Exact symbolic derivation of the D2Q9 odd-block polynomial and Schur-Cohn matrix."""
import sympy as sp

ux, w2 = sp.symbols("u_x omega_2", real=True)
lam = sp.symbols("lambda")
sqrt3 = sp.sqrt(3)
cx = [0, 1, 0, -1, 0, 1, -1, -1, 1]
cy = [0, 0, 1, 0, -1, 1, 1, -1, -1]
weights = [sp.Rational(4, 9)] + [sp.Rational(1, 9)] * 4 + [sp.Rational(1, 36)] * 4

def moment_column(j):
    x, y = cx[j], cy[j]
    x2 = sp.Rational(x * x) - sp.Rational(1, 3)
    y2 = sp.Rational(y * y) - sp.Rational(1, 3)
    return [1, x, y, x2, y2, x * y, y2 * x, x2 * y, x2 * y2]

M = sp.Matrix(9, 9, lambda i, j: moment_column(j)[i])
W = sp.diag(*weights)
D = sp.diag(*[sp.simplify((M * W * M.T)[i, i]) for i in range(9)])
expected_D = [sp.Integer(1), sp.Rational(1,3), sp.Rational(1,3),
              sp.Rational(2,9), sp.Rational(2,9), sp.Rational(1,9),
              sp.Rational(2,27), sp.Rational(2,27), sp.Rational(4,81)]
assert list(D.diagonal()) == expected_D
Minv = W * M.T * D.inv()

z = -sp.Rational(1, 2) + sp.I * sqrt3 / 2
Phi = sp.diag(*[z ** cx[j] for j in range(9)])
A = M * Phi * Minv
E = sp.zeros(9)
E[0, 0] = E[1, 1] = E[2, 2] = 1
E[3, 0] = -ux ** 2
E[3, 1] = 2 * ux
E[5, 2] = ux
Omega = sp.diag(0, 0, 0, 2, 2, 2, w2, w2, 2)
L = (sp.eye(9) - Omega + Omega * E) * A
Lodd = L.extract([2, 5, 7], [2, 5, 7])

p = sp.Poly(Lodd.charpoly(lam).as_expr(), lam)
expected_p = sp.Poly(
    lam**3 + (-1 - sp.I*sqrt3*ux)*lam**2
    + (w2-1)*(1-sp.I*sqrt3*ux)*lam + 1-w2, lam
)
assert all(sp.simplify(a-b) == 0 for a,b in zip(p.all_coeffs(), expected_p.all_coeffs()))

a = p.all_coeffs()
n = 3
S = sp.Matrix(n, n, lambda i,j: sp.simplify(sum(
    a[i-k]*sp.conjugate(a[j-k])
    - sp.conjugate(a[n-i+k])*a[n-j+k]
    for k in range(min(i,j)+1)
)))
S_expected = w2*(2-w2)*sp.Matrix([
    [1, -1 + sp.I*sqrt3*ux, 0],
    [-1 - sp.I*sqrt3*ux, 2 + 3*ux**2, -1 + sp.I*sqrt3*ux],
    [0, -1 - sp.I*sqrt3*ux, 1],
])
assert all(sp.simplify(S[i,j]-S_expected[i,j]) == 0 for i in range(3) for j in range(3))

d1 = sp.factor(S[:1,:1].det())
d2 = sp.factor(S[:2,:2].det())
d3 = sp.factor(S.det())
assert sp.factor(d1 - w2*(2-w2)) == 0
assert sp.factor(d2 - w2**2*(2-w2)**2) == 0
assert sp.factor(d3 + 3*ux**2*w2**3*(2-w2)**3) == 0

print("Exact D2Q9 odd-block characteristic polynomial: PASS")
print("Exact Schur-Cohn matrix and principal minors: PASS")
print("ALL SYMBOLIC CHECKS PASSED")
