#!/usr/bin/env python3
"""Recompute the global determinant and trace certificates with SymPy."""

from fractions import Fraction
from itertools import combinations

from sympy import Poly, symbols
from sympy.polys.domains import QQ
from sympy.polys.euclidtools import dup_invert
from sympy.polys.rings import ring

from c1_normal_form import Interval, circulation, interval, kite_curve, shape_spectrum
from verify import POLY_PT, POLY_Q_MINUS, POLY_Q_PLUS1, POLY_Q_PLUS2


U = symbols("u")
FIELD = QQ.frac_field(U)
RING, X = ring("x", FIELD)
U_RING = RING(FIELD.gens[0])
CURVE = ((U_RING-3)*(X**3+X**2)*U_RING**2
         + (5*U_RING+1)*X*U_RING + 3*U_RING**2-3*U_RING-2)


class Quotient:
    """Polynomial remainder modulo the kite curve in Q(u)[x]."""

    def __init__(self, value):
        self.poly = RING(value) % CURVE

    @classmethod
    def lift(cls, value):
        return value if isinstance(value, cls) else cls(value)

    def __add__(self, other):
        return Quotient(self.poly + self.lift(other).poly)

    __radd__ = __add__

    def __neg__(self):
        return Quotient(-self.poly)

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __rsub__(self, other):
        return self.lift(other) + (-self)

    def __mul__(self, other):
        return Quotient(self.poly * self.lift(other).poly)

    __rmul__ = __mul__

    def __truediv__(self, other):
        inverse = dup_invert(self.lift(other).poly.to_dense(), CURVE.to_dense(), FIELD)
        return Quotient(self.poly * RING.from_dense(inverse))

    def __rtruediv__(self, other):
        return self.lift(other) / self

    def __pow__(self, exponent):
        result = Quotient(1)
        for _ in range(exponent):
            result *= self
        return result

    def resultant(self):
        return CURVE.resultant(self.poly)


def hessian_blocks():
    x, u = Quotient(X), Quotient(U_RING)
    m = -x*(x+1)*u*(x*x*u-3)*(u+1)/(2*(x*x*u+1)*((x*x+2*x)*u-1))
    omega = Quotient(QQ(1, 2))+1/(1+x*x*u)+m/(1+u)
    gamma = [1,1,1,m]
    positions = [(-1,0),(1,0),(0,-x),(0,Quotient(1))]
    vertical = [[-1,-m],[-1,-m],[2,0],[0,2]]
    horizontal = [[-x,m],[x,-m],[0,0],[0,0]]

    def block(even):
        result = [[None]*2 for _ in range(2)]
        for a,b in ((0,0),(0,1),(1,1)):
            value = sum(g*omega*(u*e[a]*e[b]+v[a]*v[b] if even else v[a]*v[b])
                        for e,v,g in zip(horizontal,vertical,gamma))
            for i,j in combinations(range(4),2):
                dx = positions[i][0]-positions[j][0]
                dy = positions[i][1]-positions[j][1]
                rsq = dx*dx+u*dy*dy
                difference = dx*dx-u*dy*dy
                e,f = (horizontal[i][c]-horizontal[j][c] for c in (a,b))
                p,q = (vertical[i][c]-vertical[j][c] for c in (a,b))
                pair = difference*(u*e*f-p*q)+2*u*dx*dy*(e*q+f*p) if even else difference*p*q
                value += gamma[i]*gamma[j]*pair/(rsq*rsq)
            result[a][b] = result[b][a] = value
        return result

    return m, block(True), block(False)


def poly(coefficients, x):
    result = 0
    for coefficient in reversed(coefficients):
        result = x*result+coefficient
    return result


def check_resultants():
    m, hp, hm = hessian_blocks()

    def det(matrix):
        return matrix[0][0]*matrix[1][1]-matrix[0][1]*matrix[1][0]

    def product(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

    coupling = 8*m*(m+3)
    D = det(hp)*det(hm)/coupling**2
    inverse = [[-2*m*(m+2)/coupling,2*m/coupling],[2*m/coupling,-6/coupling]]
    matrix = product(product(inverse,hm),product(inverse,hp))
    T = matrix[0][0]+matrix[1][1]
    u = FIELD.gens[0]
    d_poly = poly(POLY_Q_MINUS,u)*poly(POLY_Q_PLUS2,u)
    checks = [
        (D, -81*u**6*(u-3)**6*(3*u-1)**2*d_poly*poly(POLY_Q_PLUS1,u)
         /(128*(u-1)**4*(u+1)**24)),
        (D/(m+1), -81*u**6*(u-3)**6*(3*u-1)**2*d_poly/(16*(u-1)**2*(u+1)**23)),
        (m+1, u**4*(u-3)**2*poly(POLY_Q_PLUS1,u)/(8*(u-1)**2*(u+1))),
        (T, u**4*(u-3)**4*(3*u-1)*poly(POLY_PT,u)/(64*(u-1)**2*(u+1)**16)),
    ]
    denominator_bound = FIELD.to_sympy((u-1)**2*(u+1)**13)
    for value, expected in checks:
        assert value.resultant() == expected
        for coefficient in value.poly.values():
            denominator = FIELD.to_sympy(coefficient).as_numer_denom()[1]
            assert Poly(denominator_bound,U,domain=QQ).rem(Poly(denominator,U,domain=QQ)).is_zero
    print("Global resultant identities and all specialization denominators verified.")


def root_box(l, lo, hi):
    left = kite_curve(interval(lo),l)
    right = kite_curve(interval(hi),l)
    assert (left.lo > 0 > right.hi) or (right.lo > 0 > left.hi)
    return Interval.bounds(lo,hi)


def check_branch_witnesses():
    for l_value, lo, hi in [
        ("0.1","-1.990228","-1.990227"),
        ("0.4","-1.609911","-1.609910"),
        ("1.25","-3.156562","-3.156561"),
        ("1.35","-0.178558","-0.178557"),
        ("2","-0.849033","-0.849032"),
    ]:
        l = interval(l_value)
        assert shape_spectrum(root_box(l,lo,hi),l)[1].hi < 0
    l = interval("1.1")
    assert shape_spectrum(root_box(l,"0.168776","0.168777"),l)[0].hi < 0
    for low, high, brackets in [
        ("1.22694","1.22696",[("-2.688","-2.687")]),
        ("2.32274","2.32277",[("-4.982","-4.980"),("-0.368","-0.366")]),
    ]:
        assert poly(POLY_Q_PLUS1,Fraction(low))*poly(POLY_Q_PLUS1,Fraction(high)) < 0
        l = Interval.bounds(low,high).sqrt()
        for lo,hi in brackets:
            value = circulation(root_box(l,lo,hi),l)+1
            assert value.hi < 0 or value.lo > 0
    print("Concave and C2 sign witnesses, and concave exclusions at the two exceptional ordinates, verified.")


if __name__ == "__main__":
    check_resultants()
    check_branch_witnesses()
