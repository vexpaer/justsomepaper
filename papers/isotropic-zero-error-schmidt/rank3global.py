"""Finite rank-three checks; the proof handles n>=10 analytically."""
from rankseven_verify import Iv,Q,comb
from fractions import Fraction
from math import floor,expm1,log,factorial

# Rational constants used in the uniform n>=10 estimates.
a=Q(109,100)
assert sum(a**j/factorial(j) for j in range(23))+a**23/factorial(23)/(1-a/24)<3
assert (1+Q(4,9))**3>3
assert Q(2,3)*a**3/6*Q(9,10)*Q(8,10)>Q(8,90)
assert a*a*Q(9,10)/2>Q(8,90)

for n in range(5,10):
    d=2**42;k=floor(expm1(log(3)/n)*d)
    lo,hi=Q(k-2,d),Q(k+3,d)
    assert (1+lo)**n<3<(1+hi)**n
    t=Iv(1-3*(1-lo)**n,1-3*(1-hi)**n)
    s=Q(3,4) if n==5 else Q(1,2)
    # Unnormalized Pauli degree squares of the trace-saturating
    # spin-flip rank-three projector.
    A0=9; A1=(1+2*s)**2+2; A3=(1-2*s)**2; A2=24-A0-A1-A3
    z=[(3*A0+A1-A2-3*A3)/24,(3*A0-A1-A2+3*A3)/24,(A0-A1+A2-A3)/24]
    mix=t/(1-A3)
    assert 0<mix.lo<mix.hi<1
    M=[Iv(comb(n,j)*lo**j,comb(n,j)*hi**j)-mix*(z[j-1] if 1<=j<=3 else 0) for j in range(n+1)]
    out=[M[1]-(1-mix)*Q(2,3),M[2],M[3]-M[4]]
    if n%2:out.append(M[n-2]-M[n-1]-M[n])
    assert min(q.lo for q in out)>0
print("Rank-three global saturation: finite checks n=5,...,9 verified.")

