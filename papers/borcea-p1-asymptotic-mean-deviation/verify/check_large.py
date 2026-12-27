"""Exact rational checks for large-but-submacroscopic Borcea offsets."""
from fractions import Fraction as Q
from math import factorial
assert sum(Q(1,factorial(k)) for k in range(6))>Q(271,100)
# Bounds throughout r>=40, r/m<=1e-8.
assert Q(42,40)==Q(105,100)
assert Q(40,41)**2>Q(95,100)
assert Q(42,328)<Q(13,100)
assert (1-Q(39,100))/Q(21,10)>Q(29,100)
assert Q(29,100)*40/(8*41)>Q(35,1000)
# Global tail: v<=r+1; near |w|<=2, v>=r/2-1>=.475r.
assert Q(7,10)*Q(475,1000)-Q(1,40)==Q(3075,10000)
assert Q(3075,10000)/(2*Q(101,100)**2)>Q(15,100)
assert Q(15,100)*Q(1,100)==Q(15,10000)
assert Q(15,10000)*10**6==1500
# High real log derivative.
assert Q(35,1000)-Q(105,100)/(200*Q(99,100))>Q(29,1000)
assert Q(105,100)/(10**8*Q(99,100)*Q(29,1000)**2)<Q(1,1000)
assert 2/Q(15,10000)/Q(27,10)**1500<Q(1,1000)
# Low beta: parameter r/Qscale and cutoff length.
assert Q(1,10**8)/Q(29,100)<Q(186,10**6)**2
assert Q(29,100)*10**8/10000>53**2
assert Q(105,100)/10**8<Q(103,10**6)**2
assert Q(1,4)-Q(1,300)/Q(99,100)>Q(246,1000)
assert 4*Q(41,40)*Q(186,10**6)*6<Q(5,1000)
assert Q(995,2000)-Q(1,300)/Q(99,100)>Q(49,100)
# Gaussian moment bounds: pi<22/7.
pi_hi=Q(22,7)
for k,A,B in [(Q(246,1000),Q(179,100),Q(364,100)),(Q(49,100),Q(127,100),Q(13,10))]:
    assert pi_hi/(4*k)<A*A and pi_hi/(16*k**3)<B*B
assert (Q(179,100)+Q(364,100))/Q(99,100)**2<Q(56,10)
assert (Q(127,100)+Q(13,10))/Q(99,100)**2<Q(263,100)
assert Q(56,10)/6+Q(3,1000)<1
assert Q(263,100)/3+Q(3,1000)<1
# Tail boundary E(t0)F(t0)/Z bounded by x exp(-.246x²)/(3*.99), x>=53.
assert 53/Q(27,10)**690/(3*Q(99,100))<Q(1,10**6)
# Small transform |z|<=3: gamma perturbation.
assert 4*Q(41,40)*Q(186,10**6)*3<Q(3,1000)
assert 2*4*Q(41,40)*Q(186,10**6)*3 < Q(68,1000)**2
assert pi_hi/(2*Q(997,1000)**3)<Q(126,100)**2
assert pi_hi/(2*Q(997,1000))<Q(126,100)**2
assert Q(68,1000)/2*Q(126,100)<Q(43,1000)
err=Q(186,10**6)*6**3/(3*(1-6*Q(186,10**6)))
assert err<Q(135,10000)
assert Q(135,10000)/(1-Q(135,10000))*Q(126,100)<Q(175,10000)
assert 1/(6*Q(997,1000)*Q(27,10)**17)<Q(1,10**6)
assert 1/(12*Q(49,100)*Q(27,10)**17)<Q(1,10**6)
assert Q(103,10**6)/Q(15,10000)/Q(27,10)**1500<Q(1,10**6)
assert Q(175,10000)+3*Q(1,10**6)<Q(18,1000)
assert Q(219,1000)-Q(43,1000)-Q(18,1000)>Q(15,100)
assert 2/Q(27,10)**39<Q(1,1000)
assert Q(103,10**6)/Q(27,10)**39<Q(1,1000)
print("PASS exact large-offset constants; no floating point")
