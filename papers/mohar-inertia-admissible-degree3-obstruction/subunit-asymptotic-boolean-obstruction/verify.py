#!/usr/bin/env python3
"""Exact rational, outward-rounded certificate for the subunit asymptotic coefficient."""
from fractions import Fraction as F
from math import factorial

# Machin's identity pi=16 arctan(1/5)-4 arctan(1/239).
def atan_bounds(n, N):
    partial = sum((F((-1)**k, (2*k+1)*n**(2*k+1))
                   for k in range(N)), F(0))
    nxt = F((-1)**N, (2*N+1)*n**(2*N+1))
    return min(partial,partial+nxt), max(partial,partial+nxt)

l5,u5 = atan_bounds(5, 14)
l239,u239 = atan_bounds(239, 5)
pi_lo, pi_hi = F(31415926,10**7), F(31415927,10**7)
assert pi_lo < 16*l5-4*u239 <= 16*u5-4*l239 < pi_hi
alpha=F(37,15)
assert pi_lo*pi_lo>4*alpha  # subunit coefficient
a_lo,a_hi=F(200029,100000),F(200031,100000)
assert alpha*a_lo*a_lo<pi_lo*pi_lo
assert alpha*a_hi*a_hi>pi_hi*pi_hi

def sinh_over_x_term(x,n):
    return x**(2*n)/factorial(2*n+1)
A_lo=sum((sinh_over_x_term(a_lo,n) for n in range(7)),F(0))
A_hi=sum((sinh_over_x_term(a_hi,n) for n in range(7)),F(0))
A_hi+=F(40,39)*sinh_over_x_term(a_hi,7)
assert a_hi*a_hi/(16*17)<F(1,40)
assert A_hi<2

# These estimates justify the analytic tail bounds in the paper.
assert sum((F(1,k*k) for k in range(1,11)),F(0))+F(1,10)<F(5,3)
assert F(8,37)*F(5,3)+F(15,22)*F(10,3)<F(8,3)
x=F(8,3)
exp_upper=sum((x**n/factorial(n) for n in range(15)),F(0))
exp_upper+=F(6,5)*x**15/factorial(15)
assert x/16<F(1,5) and exp_upper<15
assert F(60,1)/alpha<25
assert 28**2<800
assert F(8,37)*F(5,3)+F(15,22)*(F(4,28)+F(1,800))<F(1,2)
assert F(8,1)/alpha<4
assert F(8,37)+F(10,11)<2
# cosh(a)>3, used solely for the comparison to the continuous LP.
assert 1+a_lo*a_lo/2+a_lo**4/24>3

K,M,S=800,1600,10**15
def d(k):
    return 3 if k==1 else (37*k*k+7)//15
assert all(d(k+1)>d(k) for k in range(M))
assert all(abs(F(d(k))-alpha*k*k)<=F(8,15) for k in range(M+1))
assert max(F(d(k))-alpha*k*k for k in range(M+1)) - min(F(d(k))-alpha*k*k for k in range(M+1)) <= 1
def floor_scaled(value):
    return (value.numerator*S)//value.denominator
def ceil_scaled(value):
    return -((-value.numerator*S)//value.denominator)

L,U=[],[]
updates=0
tail=1-F(2,M)
for k in range(K+1):
    rlo,rhi=S,S
    for l in range(M+1):
        if l==k:
            continue
        num=15*(1+d(l))*37*abs(l*l-k*k)
        den=(15+37*l*l)*15*abs(d(l)-d(k))
        assert num>0 and den>0
        rlo=rlo*num//den
        rhi=(rhi*num+den-1)//den
        updates+=1
    coeff=F(1) if k==0 else F(30,15+37*k*k)
    L.append(F(floor_scaled(A_lo*coeff*F(rlo,S)*tail),S))
    U.append(F(ceil_scaled(A_hi*coeff*F(rhi,S)/tail),S))
    assert 0<L[-1]<=U[-1]
assert updates==1281600
B_plus=sum(U[1::2],F(0))-1+F(4,2*K)

def residual(v):
    b=1-v
    upper=sum(((U[k] if k%2==0 else -L[k])*b**(d(k)+1)
               for k in range(7)),F(0))
    upper+=F(25,49)*b**(d(7)+1)/v
    return 1-upper

threshold=F(103,250)
r66=residual(F(66,100))
assert B_plus<threshold<r66
grid=[]
for i in range(340,660):
    lo,hi=F(i,1000),F(i+1,1000)
    val=residual(lo)+residual(max(1-hi,lo))+residual((1-hi)/2)
    assert threshold<val
    grid.append(val)
assert len(grid)==320
minimum=min(grid)
assert B_plus<F(411314,10**6)
assert r66>F(428096,10**6)
assert minimum>F(413425,10**6)
print("PASS: Machin, squared endpoints, Taylor, coefficient and analytic tail bounds.")
print("PASS:",updates,"outward product-factor updates;",len(grid),"strict grid inequalities.")
print("B_plus < 0.411314; R_-(0.66) > 0.428096; min grid > 0.413425.")
print("All exact comparisons pass at threshold 103/250.")

