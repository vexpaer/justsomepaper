"""Audit the exact antipodal plateau in the large isosceles sector."""
from fractions import Fraction as F
from math import sqrt, acos, cos, sin
from random import Random

def disc(M):
    a=(M-2)**2
    return 64+a*a-(4*M+16)*a

assert disc(F(2209,625))==F(-215506430739,152587890625)
checks=0
for a in range(188,201):
    m=F(a,100);M=m*m
    assert disc(M)<0
    for n in range(1,101):
        q=F(n,100);t=q*q;h2=1-t
        v0=(M+2*t-2)/(2*m*q)
        if not 0<v0<=1 or not (m-2*q)**2 <= 4-M: continue
        assert q >= (M-1)/(M+1)
        h4=4*h2*(1/M+(1-v0*v0)/t)
        gap=(M+8)*t*t-(8+(M-2)**2)*t+(M-2)**2
        assert 1-h4==gap/(M*t*t) and gap>0
        checks+=1

rng=Random(1918);replays=0
for m in (1.88,1.881,1.895,1.91,1.95,1.975,1.99,1.999):
    c=sqrt(4-m*m)
    for _ in range(12000):
        q=1-(1-(m-c)/2)*rng.random()**2; h=sqrt(1-q*q)
        co=min(1.,(m*m+4*q*q-c*c)/(4*m*q))
        th=acos(co)*(2*rng.random()-1)
        x,y=cos(th),sin(th); z=2*rng.random()-1
        s=15*rng.random()**3
        D=sqrt(h*h+q*q*z*z)
        lower=sqrt(q*q+h*h*z*z+s*s+2*s*(q*x+h*z*y))
        assert lower+1e-14>=1-D/m+m*s/2
        replays+=1
print(f"PASS: {checks} exact rational coefficient checks and {replays} geometric projection checks")
