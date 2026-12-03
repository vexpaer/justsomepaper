#!/usr/bin/env python3
"""Exact spectral checks for translating and rotating kites at m = -3."""

from fractions import Fraction

from c1_normal_form import Interval, interval, matrix_product, spectral


def translating_shape():
    # The equation is cubic in u=l². Its only real root is isolated here.
    poly = lambda u: ((3*u - 39)*u + 153)*u - 125
    lo = Fraction("1.098681656851")
    hi = Fraction("1.098681656852")
    assert poly(lo) < 0 < poly(hi)
    assert poly(Fraction(3)) > 0 and poly(Fraction(17, 3)) > 0
    u = Interval.bounds(lo, hi)
    l = u.sqrt()
    k = (3*u-5)/(l*(u-7))
    return k, l


def translating_linearization(k, l):
    """Linearize (q, p) at fixed P, with neither angle nor impulse frozen."""
    positions = [(-1, 0), (1, 0), (0, -k), (0, l)]
    circulations = [1, 1, 1, -3]
    # At fixed P, the centroid of vortices 1–3 relative to vortex 4 is fixed.
    basis = [
        [(-1, 0), (1, 0), (0, 0), (0, 0)],
        [(Fraction(-1, 3), 0), (Fraction(-1, 3), 0), (Fraction(2, 3), 0), (0, 0)],
        [(0, -1), (0, 1), (0, 0), (0, 0)],
        [(0, Fraction(-1, 3)), (0, Fraction(-1, 3)), (0, Fraction(2, 3)), (0, 0)],
    ]
    columns = []
    for perturbation in basis:
        dv = []
        for i, ((a, b), (x, y)) in enumerate(zip(positions[:3], perturbation)):
            vx, vy = interval(0), interval(0)
            for j, ((c, d), (X, Y)) in enumerate(zip(positions, perturbation)):
                if i == j:
                    continue
                dx, dy = interval(a-c), interval(b-d)
                denominator = (dx*dx + dy*dy)**2
                real = circulations[j]*(dx*dx-dy*dy)/denominator
                imag = 2*circulations[j]*dx*dy/denominator
                vx += imag*(x-X)-real*(y-Y)
                vy -= real*(x-X)+imag*(y-Y)
            dv.append((vx, vy))
        qx, qy = ((b-a)/2 for a, b in zip(dv[0], dv[1]))
        px, py = (c-(a+b)/2 for a, b, c in zip(*dv))
        columns.append([qx, px, qy, py])
    return [list(row) for row in zip(*columns)]


def rotating_hessian(u):
    denominator = 3*u*(u+1)**2*(9*u+1)**2
    xx = (((((81*u-99)*u-486)*u-30)*u+21)*u+1)/denominator
    yy = ((((((486*u+1161)*u-801)*u-606)*u-180)*u-27)*u-1)/denominator
    return xx, yy


def check_zero_total_circulation():
    k, l = translating_shape()
    assert k.within("0.27", "0.28") and l.within("1.04", "1.06")
    T, D, delta = spectral(translating_linearization(k, l))
    assert T.within("-21", "-19") and D.within("57", "58") and delta.lo > 0

    e_xx, e_yy = rotating_hessian(interval(Fraction(1, 3)))
    assert e_xx.within("-0.51", "-0.49") and e_yy.within("-2.01", "-1.99")
    a_xx, a_yy = rotating_hessian(1 + 2/interval(3).sqrt())
    assert a_xx.within("-0.13", "-0.12") and a_yy.within("2.92", "2.94")
    print(f"m=-3 translation: T={T}, D={D}, discriminant={delta}.")
    print(f"m=-3 rotating isosceles kite: Hessian diagonal {a_xx}, {a_yy}.")


if __name__ == "__main__":
    check_zero_total_circulation()
