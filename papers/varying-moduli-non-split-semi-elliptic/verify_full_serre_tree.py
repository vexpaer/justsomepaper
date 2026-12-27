#!/usr/bin/env python3
"""Replay the affine congruences, Fourier aliases, and sigma trace formulas."""
from fractions import Fraction as Q

cong = alias = rec = 0
for p in (3, 5, 7, 11, 13, 17):
    for a in range(2,5):
        m = p**(a-1)
        q = p*m
        for s in (0,1,min(p-2,3)):
            y = 1+s*m
            for j in (0,1,m//2,m-1):
                for r in range(p):
                    for u,v in ((1,1),(2,3),(p+1,m-1)):
                        image = (u*(j+r*m)+v*y)%q
                        assert image%m==(u*j+v)%m
                        assert y%m==1
                        cong+=2
            for k in {1,m//2,m//p}:
                for l in range(8):
                    n=k+m*l
                    assert Q(n*y-k,m)==s*k+l*(1+s*m)
                    n=m-k+m*l
                    assert p*n-Q(n*y+k,m)==(p-s)*(m-k)-1+l*((p-s)*m-1)
                    alias+=2

for p in (3,5,7,11,13,17):
    for level in range(1,16):
        assert p*(p**(level+1))==p*(p+1)*p**level-p**2*p**(level-1)
        rec+=1
    for parent,child in ((Q(3,7),Q(11,9)),(Q(0),Q(1)),(Q(-3),Q(4))):
        t=[child,(p+1)*child-p*parent]
        for r in range(2,24):
            t.append((p+1)*t[-1]-p*t[-2])
        for r,got in enumerate(t):
            R=Q(p**(r+1)-1,p-1)
            assert got==parent+R*(child-parent)
            assert (got+(R-1)*parent)/R==child
            rec+=2
print(f"PASS: {cong} affine congruences, {alias} Fourier aliases, {rec} recurrence identities")

try:
    import mpmath as mp
except ImportError:
    mp=None
if mp:
    mp.mp.dps=62
    seen=0
    max_error=mp.mpf(0)
    for tau in (mp.mpc('.17','.91'),mp.mpc('-.41','1.32'),mp.mpc('.31','.44')):
        T=mp.exp(2*mp.pi*mp.j*tau)
        for p,m in ((5,5),(7,7),(5,25),(11,11)):
            q=p*m
            # DLMF zeta series sampled directly on the compressed row for
            # nome T**p, not the resulting finite Fourier alias sum.
            for s in (0,1,2):
                values=[]
                for j in range(m):
                    z=(j+(1+s*m)*tau)/m
                    ss=mp.fsum([(T**p)**n*mp.sin(2*mp.pi*n*z)/(1-(T**p)**n)
                               for n in range(1,80)])
                    values.append((mp.pi*mp.cot(mp.pi*z)+4*mp.pi*ss+
                                   2*mp.pi*mp.j*(mp.mpf(s)+mp.mpf(1)/m)/p)/(-2*mp.pi*mp.j))
                for k in (0,1,m//2):
                    direct=mp.fsum([values[j]*mp.exp(-2*mp.pi*mp.j*k*j/m)
                                   for j in range(m)])/m
                    if k:
                        direct/=mp.exp(2*mp.pi*mp.j*tau*k/m)
                        target=mp.fsum([T**(s*k+l*(1+s*m))/(1-T**(p*(k+l*m)))-
                                       T**((p-s)*(m-k)-1+l*((p-s)*m-1))/(1-T**(p*(m-k+l*m)))
                                       for l in range(100)])
                    else:
                        target=mp.mpf('0.5')-(mp.mpf(s)+mp.mpf(1)/m)/p+mp.fsum([
                            (T**(l*(1+s*m))-T**(l*((p-s)*m-1)))/(1-T**(p*l*m))
                            for l in range(1,100)])
                    max_error=max(max_error,abs(direct-target))
                    seen+=1
    assert max_error<mp.mpf('1e-53')
    print(f"PASS: {seen} numerical DFT comparisons, maximum error {mp.nstr(max_error, 5)}")
