"""Independent algebra and finite checks for the local isosceles continuation."""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import cos, sin, sqrt, acos
from random import Random

checks=0
for a in range(174,200):
    m=F(a,100)
    for j in range(80,101):
        q=F(j,100)
        A=1+m*m/4-m*q
        B=m*q-2
        assert 4*A-B*B==m*m*(1-q*q)
        checks+=1

getcontext().prec=65
D=Decimal
rng=Random(1718)
numeric=0
for raw in ("1.735","1.74","1.76","1.8","1.85","1.9","1.95","1.99"):
    m=D(raw)
    c0=2*(2*m+(m*m-3).sqrt())/(m*m+1)-m
    for factor in (D("0.0001"),D("0.001"),D("0.01")):
        c=c0+factor*(2-m-c0)
        q=(m+c)/2
        h=(1-q*q).sqrt()
        A=1+m*m/4-m*q
        B=m*q-2
        ub=(-B-h*m*h/(4*A-h*h).sqrt())/(2*A)
        target=h*(m*(4*A-h*h).sqrt()-B)/(2*A)
        den=(1+B*ub+A*ub*ub).sqrt()
        assert 0<ub<1 and target<2
        assert abs((B+2*A*ub)/den+h)<D("1e-60")
        assert abs(2*den+h*ub-target)<D("1e-60")
        # Independent geometry evaluations at the same small radius budget,
        # varying the opening, heavy angle, and imbalance. Not part of proof.
        M,C,U=float(m),float(c),float(ub)
        lo,hi=(M-C)/2,(M+C)/2
        for k in range(3200):
            frac=(rng.random())**3
            Q=hi-(hi-lo)*frac
            H=sqrt(max(0.,1-Q*Q))
            psmax=acos(max(-1.,min(1.,(M*M+4*Q*Q-C*C)/(4*M*Q))))
            angle=psmax*(2*rng.random()-1)
            z=2*rng.random()-1
            a,b,d=(1-U)/M,U*(1+z)/2,U*(1-z)/2
            vx,vy=cos(angle),sin(angle)
            s1=sqrt(a*a+b*b+2*a*b*(Q*vx+H*vy))
            s2=sqrt(a*a+d*d+2*a*d*(Q*vx-H*vy))
            S=M*(s1+s2)+sqrt(Q*Q*(b-d)**2+H*H*(b+d)**2)
            assert S+2e-12>=float(target)
            numeric+=1
print(f"PASS: {checks} exact identities, 24 high-precision stationary points, {numeric} direct geometric evaluations")
