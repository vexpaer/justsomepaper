#!/usr/bin/env python3
from fractions import Fraction as Q
for d in range(2,129):
    # Two local Bell pairs: each original swap has overlap 1/d.
    beta=(1-Q(2,d)+1)/4
    assert beta==Q(d-1,2*d)
    # Spectrum of alpha_d^{Gamma}: positive sector and the single negative mode.
    assert (d*d-1)*Q(1,d*(d-1))+Q(1,d)==1+Q(2,d)
    assert 1+Q(2,d)<=2 and ((1+Q(2,d)<2)==(d>=3))
    assert beta<=Q(1,2)
print("PASS: exact Bell-pair overlap, partial transpose trace norm and strict LOCC threshold inequality")
