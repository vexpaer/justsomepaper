"""Exact arithmetic checks for the N-group necessary bound (not a full proof)."""
from fractions import Fraction as F
from math import comb, factorial
import sympy as S
u,y=S.symbols("u y")
prev=[]
for j in range(1,9):
    c=S.expand(S.Rational(2)**(1-j)*sum(S.binomial(2*h,h)*S.binomial(2*(j-h),j-h)*(-1)**(j-h)*(1+2*u)**h for h in range(j+1))/4**j)
    assert S.Poly(c,u).degree()==j
    assert S.Poly(c,u).LC()==S.Rational(comb(2*j,j),2**(2*j-1))
    prev.append(c)
for n in (2,3,4,5):
    us=[S.Rational(i,7) for i in range(n)]
    mat=S.Matrix([[1 if j==0 else prev[j-1].subs(u,x) for j in range(n)] for x in us])
    expected=S.prod(S.Poly(prev[j-1],u).LC() for j in range(1,n))*S.prod(us[j]-us[i] for i in range(n) for j in range(i+1,n))
    assert mat.det()==expected
k=F(1,1000)
raw3=F(9,2)+18*k+7+81*k/(1-3*k)
assert raw3<F(1161,100)
assert 9+81/(1-3*k)<91
raw6=F(1,2)+k/2+1+k/(1-k)
assert raw6<F(1503,1000)
def normalized_bound(a,b,E,M):
    # E is raw remainder/k^3, M mean remainder/k^4
    pminus=abs(a)+abs(b)*k/2
    P=1+k*pminus
    mu_lower=1-M*k**4
    return (E+abs(b)/2*pminus+M*k*P)/mu_lower
assert normalized_bound(F(1),F(3),raw3,F(91))<14
assert normalized_bound(F(0),F(1,2),2*k,F(2))<F(1,100)
assert normalized_bound(F(-1,3),F(1,3),raw6,F(2))<2
# Taylor cancellation at exact (3,4,6) coefficients.
a=[F(1),F(0),F(-1,3)]; b=[F(3),F(1,2),F(1,3)]; g=[1,-4,3]
assert sum(g)==0 and sum(x*z for x,z in zip(a,g))==0 and sum(x*z for x,z in zip(b,g))==2
assert F(708,1000)**2>F(1,2)
assert F(708,1000)+(14+4*F(1,100)+3*2)*k<F(3,4)
print("PASS: 8 exact polynomial coefficients, 4 Vandermonde determinants, 8 analytic rational remainder/normalization and cancellation checks.")

