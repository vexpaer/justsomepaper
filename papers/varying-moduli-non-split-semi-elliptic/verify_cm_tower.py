#!/usr/bin/env python3
"""Check the CM tower kernel sum, trace defect and Fourier margins."""
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 65
pi = mp.pi
for ell in range(2, 401):
    ell = Fraction(ell)
    err = (1 + (ell+1)/ell**2 + ell**-3)/8
    assert (1-1/ell)*(1-1/ell**2) > err
    assert 1-1/ell > (1+1/ell)/8
assert 24 * Fraction(1,200) / (1-Fraction(1,200))**3 < Fraction(1,8)

def A(t):
    q=mp.exp(2*pi*1j*t)
    return pi**2/3*(1-24*mp.fsum(j*q**j/(1-q**j) for j in range(1,100)))

sums=traces=0
for tau in (1j, 1j*mp.sqrt(2), (1+mp.sqrt(3)*1j)/2, (1+mp.sqrt(7)*1j)/2):
    qt=mp.exp(pi*1j*tau)
    eta=A(tau)

    def wp(x,y):
        # Periodic reduction is exact in rational lattice coordinates.
        x,y=Fraction(x),Fraction(y)
        x-=round(x)
        y-=round(y)
        z=pi*(mp.mpf(x.numerator)/x.denominator + tau*mp.mpf(y.numerator)/y.denominator)
        f,d,d2=(mp.jtheta(1,z,qt,j) for j in range(3))
        return pi**2*((d/f)**2-d2/f)-eta

    def kernelsum(q, v=0, ell=1):
        return mp.fsum(wp(Fraction(j,q),Fraction(j*v,ell)) for j in range(1,q))

    for ell in (2,3,5,7):
        horizontal={0:mp.mpf(0)}
        total=mp.fsum(kernelsum(ell, v, ell) for v in range(ell))
        total+=mp.fsum(wp(0,Fraction(j,ell)) for j in range(1,ell))
        assert abs(total)<mp.mpf('1e-53')
        traces+=1
        for a in range(1,4 if ell<=5 else 3):
            q=ell**a
            horizontal[a]=kernelsum(q)
            exp=q**2*A(q*tau)-q*eta
            assert abs(horizontal[a]-exp)<mp.mpf('1e-52'), (tau,ell,a)
            sums+=1
            if a>=2:
                avg=mp.fsum(kernelsum(q,v,ell) for v in range(ell))/ell
                expected=(ell+1)*horizontal[a-1]-ell*horizontal[a-2]
                assert abs(avg-expected)<mp.mpf('1e-52'), (tau,ell,a)
                assert abs(avg-horizontal[a])>1
                traces+=1
print(f"PASS: 799 exact rational comparisons, {sums} kernel identities and {traces} Galois-orbit sum comparisons.")
