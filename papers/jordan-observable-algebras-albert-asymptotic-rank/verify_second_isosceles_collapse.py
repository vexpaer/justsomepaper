"""Replay for the second isosceles collapse, at c0=2-m."""
from fractions import Fraction as F
from math import acos, cos, sin, sqrt
from random import Random

checks=0
for i in range(174,200):
    m=F(i,100); c0=2-m; L=m-1; alpha=c0/L**2
    assert 0<alpha<1
    for j in range(101):
        q=L+(1-L)*F(j,100)
        h2=1-q*q
        v1=(m*m+4*q*q-c0*c0)/(4*m*q)
        assert 0<v1<=1
        k2=m*m*h2*(1-v1*v1)
        assert k2<=alpha*alpha*q**4
        assert 1-k2/(q*q)>=h2
        if h2<=c0*c0/4:
            assert (2*q*v1-m)>0 and (2*q*v1-m)**2>h2
        checks+=1

rng=Random(1818)
trials=0
for m in [1.733,1.74,1.76,1.8,1.85,1.9,1.95,1.99]:
    c0=2-m; L=m-1; alpha=c0/L**2
    g0=min(c0/2,c0*(1-alpha*alpha)*L*L/4)
    for d in [-.99*g0*g0/4,-.2*g0*g0/4,0.,1e-4*c0*c0]:
        c=c0+d
        qlo,qhi=(m-c)/2,min(1.,(m+c)/2)
        hv=sqrt(max(0,1-qhi*qhi))
        target=m+hv
        # Independently include the endpoint value and random points
        # throughout the allowed angle and radius domain.
        for i in range(2400):
            u=1-rng.random()**3
            z=(2*rng.random()-1)*(rng.random()**2)
            q=qhi-(qhi-qlo)*rng.random()**4
            h=sqrt(max(0,1-q*q))
            vmax=(m*m+4*q*q-c*c)/(4*m*q)
            theta=acos(max(-1.,min(1.,vmax)))*(2*rng.random()-1)
            a,b,j=(1-u)/m,u*(1+z)/2,u*(1-z)/2
            x,y=cos(theta),sin(theta)
            value=m*(sqrt(a*a+b*b+2*a*b*(q*x+h*y))
                     +sqrt(a*a+j*j+2*a*j*(q*x-h*y)))+sqrt(h*h*u*u+q*q*(b-j)**2)
            assert value+3e-12 >= target
            trials+=1
print(f"PASS: {checks} exact angle inequalities and {trials} independent geometric checks")
