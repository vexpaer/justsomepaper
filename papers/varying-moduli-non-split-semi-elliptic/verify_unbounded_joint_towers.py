#!/usr/bin/env python3
"""Check the completed zeta multiplication trace and horizontal defects."""
from fractions import Fraction
from functools import lru_cache
import mpmath as mp

mp.mp.dps=65
pi=mp.pi
trace=defect=0
for tau in (1j, mp.mpf('0.26')+mp.mpf('1.03')*1j,
            (-1+mp.sqrt(3)*1j)/2, mp.mpf('0.48')+mp.mpf('1.29')*1j):
    Q=mp.exp(2j*pi*tau)
    coef=[Q**j/(1-Q**j) for j in range(1,90)]
    @lru_cache(None)
    def B(x,y=Fraction(0)):
        x=x-round(x)
        y=y-round(y)
        yy=mp.mpf(y.numerator)/y.denominator
        z=mp.mpf(x.numerator)/x.denominator+yy*tau
        return pi*mp.cot(pi*z) + 4*pi*mp.fsum(c*mp.sin(2*pi*j*z) for j,c in enumerate(coef,1)) + 2j*pi*yy

    for ell in (2,3,5,7):
        for x,y in ((Fraction(1,3),Fraction(1,5)),(Fraction(2,7),Fraction(-1,4)),
                    (Fraction(1,ell),Fraction(0)),(Fraction(1,ell**2),Fraction(0))):
            actual=mp.fsum(B((x+j)/ell,(y+k)/ell) for j in range(ell) for k in range(ell))
            assert abs(actual-ell*B(x,y))<mp.mpf('1e-52')
            trace+=1
        for a in range(2,13):
            q=ell**a
            delta=B(Fraction(1,q))-B(Fraction(ell,q))/ell
            assert abs(delta-q*(1-mp.mpf(1)/ell**2))<100*mp.mpf(1)/q
            assert abs(delta)>q/4
            defect+=1
print(f"PASS: {trace} numerical full-kernel traces and {defect} horizontal defects.")
