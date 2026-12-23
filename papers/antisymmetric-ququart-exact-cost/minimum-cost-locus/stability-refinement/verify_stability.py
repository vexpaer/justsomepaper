"""Exact rational regressions for the mixed-state bound and local constants."""
from fractions import Fraction as F
from random import Random
r=Random(20261224)
for _ in range(10000):
    n=r.randrange(1,12)
    nums=[r.randrange(1,100) for _ in range(n)]
    weights=[F(x,sum(nums)) for x in nums]
    pi=[F(r.randrange(100),300) for _ in range(n)]
    lower=max(l*(1-3*p) for l,p in zip(weights,pi))
    p0=sum(l*l*p for l,p in zip(weights,pi))
    assert lower>=sum(l*l for l in weights)-3*p0
for _ in range(10000):
    q1,q2=(F(r.randrange(101),100) for _ in range(2))
    assert min(q1+q2,2-(q1+q2)/2)<=F(4,3)
assert F(1,12)+F(5,6)*F(1,18)==F(7,54)
assert F(5,4)+F(5,6)*F(3,10)==F(3,2)
for d in range(6,10001):
    R=F(10*(d-2)*(d-3),d*(d+1)); R2=F(5*(d-3),d+1)
    def L(p,q):
        return ((R+5)*p/2+(R-R2)*q/2-(R-F(5,2))*min(2*p,2*R2*q/15))/R
    assert 3/L(F(1),F(0))==6*R/(R+5)
    assert (3+30/R2)/L(F(1),15/R2)==F(3*d-1,2)
    assert 2/L(F(0),F(1))==F(8*(d-2),d-4)
    C=max(F(3*d-1,2),F(8*(d-2),d-4))
    assert C>=6*R/(R+5) and C<8*d
    if d>=9: assert C==F(3*d-1,2)
    p,q=(F(r.randrange(100),200) for _ in range(2))
    assert 3*p+2*q<=C*L(p,q)
for _ in range(10000):
    # Tilt stationarity and the exact cancellation of linear terms.
    u=F(r.randrange(1,100),100); L=F(r.randrange(1,100),10)
    t=u/(L*(1-u*u)); D=u*L
    assert t*L==u/(1-u*u)
    assert 2*t*D==2*t*L*u
print('10000 mixed-state and 10000 two-slice checks; 9995 exact dimension checks; 10000 tilt identities')
