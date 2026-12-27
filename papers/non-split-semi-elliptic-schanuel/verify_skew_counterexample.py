#!/usr/bin/env python3
"""Independent Jacobi/theta replay of the skew-Serre cancellation."""
from fractions import Fraction as Q
import mpmath as mp

D = 4**3 - 27
j = Q(1728 * 4**3, D)
assert D == 37 and j == Q(110592, 37) and j.denominator != 1

with mp.workdps(85):
    e3, e2, e1 = sorted(mp.polyroots((4, 0, -4, -1)))
    c = mp.sqrt(e1-e3)
    m = (e2-e3)/(e1-e3)
    period = 2*mp.ellipk(m)/c
    nome = mp.exp(-mp.pi*mp.ellipk(1-m)/mp.ellipk(m))
    w = mp.pi/period
    theta = lambda z: mp.jtheta(1, z, nome)
    a = mp.diff(theta, 0)
    h = -(w*w)*mp.diff(theta, 0, 3)/(3*a)

    def sigma(z):
        return theta(w*z)*mp.exp(h*z*z/2)/(w*a)

    def zeta(z):
        return h*z+w*mp.diff(theta, w*z)/theta(w*z)

    def wp(z):
        return e3+c*c/mp.ellipfun("sn", c*z, m)**2

    def serre(p, q):
        return sigma(p-q)*mp.exp(p*zeta(q))/(sigma(p)*sigma(q))

    for den in (20, 40, 80, 160, 320):
        x = mp.mpf(1)/den
        y = mp.sqrt(2)*x
        t = y*zeta(x)-x*zeta(y)
        assert t > 0
        assert abs(t-1/mp.sqrt(2)) < 3*x**4
        R = serre(x,y)*serre(y,-x)*mp.exp(t)
        target = wp(x)-wp(y)
        residual = abs(R-target)/abs(target)
        assert target > 0 and residual < mp.mpf("1e-75")
        print(f"eps=1/{den}, t={mp.nstr(t,12)}, relative residual={mp.nstr(residual,4)}")
