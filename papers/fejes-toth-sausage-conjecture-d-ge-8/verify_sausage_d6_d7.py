from fractions import Fraction as Q
from math import comb
# Archimedean pi lower bound: 3.14159 < pi. Machin certificate optional
# 16 atan(1/5) - 4 atan(1/239)
def arctan_partial(x,n): return sum((-1)**j*x**(2*j+1)/ (2*j+1) for j in range(n+1))
assert 16*arctan_partial(Q(1,5),5)-4*arctan_partial(Q(1,239),2)>Q(314159,100000)
def t2(a):return (2-a*a)**2/(a*a*(4-a*a))
def coeff(d,n):
 c=Q(1)
 for k in range(n):c*=Q(d,2)+k;c/=k+1
 return c
def Kupper(d,t,N=30):
 assert N%2==0
 return sum((-1)**n*coeff(d,n)*t**n/(d-1+2*n) for n in range(N+1))
def lower(d,C,a,x):
 return a**d/(d-1)-C*Kupper(d,t2(a)/(x*x))
C6=Q(640000,314159); C7=Q(35,16)
L=Q(22,25)
def I(n):
 m=5+2*n
 return (L**(1-m)-1)/(m-1)-(L**(3-m)-1)/(m-3)
J=I(0)/5-C6*sum(Q((-1)**n*comb(n+2,2),3**n*(5+2*n))*I(n) for n in range(31))
assert J>Q(1,30000)
assert lower(6,C6,Q(1),Q(23,25))>0
assert lower(6,C6,Q(103,100),Q(1))>0
assert lower(7,C7,Q(103,100),Q(1))>0
for x,b in [(Q(1),Q(-1,5000)),(Q(97,100),0),(Q(94,100),Q(1,2500))]:
 # d7 actual G at a=1: (tmin/x)^6 times bracket
 value=lower(7,C7,Q(1),x)/(27*x**6)
 assert value>b
 print('d7',x,float(value))
# rational bounds for geometric packing, t<=tmin/.88, a≤1.03
A=Q(103,100); c=L; zhi=Q(47,50); zlo=Q(3,4)
assert (1/(3*c*c))<Q(657,1000)**2
# z^2-a t z-a²/4 ≤0
assert zhi**2-Q(657,1000)*zhi-A*A/4>0
assert c*c*(1-A*A/4)>zlo*zlo
assert c*c*(1-A*A/4)>(zhi/Q(5,4))**2 # z/(c sqrt...) <1.25
assert 1-Q(1,4)**2-(zhi-zlo)**2>zhi*zhi
assert 2*c*c-1>Q(1,2)
# other normal dot at most .5*x+sqrt(3)/2 sqrt(1-x²), decreasing x≥c
assert Q(3,4)*(1-c*c)<(c/2)**2 # bound < c
# own active cap upper t<=1/(sqrt(3)*.92*.88); a/cos below sqrt(2)
Tmax2=1/(3*Q(23,25)**2*c*c)
assert Tmax2<1 and A*A*(1+Tmax2)<2
# G'_d positive after tmin: R^6≥(4/3)^3 > C6; R^7≥R^6>C7
assert Q(64,27)>max(C6,C7)
# d7 positive shell lower vs entire negative core; sqrt lower .4, sqrt upper .25
positive=Q(1,2500)*Q(2,100)*Q(19,100)*Q(4,10)
negative=Q(1,5000)*Q(3,100)*Q(6,100)*Q(1,4)
assert positive>negative
print('d6 normalized cap lower',float(J), '> 1/30000')
print('d7 cap lower',float(positive-negative))
