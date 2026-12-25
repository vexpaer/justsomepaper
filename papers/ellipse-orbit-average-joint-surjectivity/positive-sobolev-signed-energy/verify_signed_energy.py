#!/usr/bin/env python3
"""Exact finite-mode replay of the signed H^-s energy calculation.
The all-mode lower bound and Taylor-form estimate are analytic in the paper.
No floating point is used here.
"""
from fractions import Fraction as F
from itertools import product

def j(n,m): return F(1, (1+n*n)**m)
def b(n,k):
    if abs(n-k)!=2: return F(0)
    return F(-1 if n==0 or k==0 else 1, 2)
def x(k,l):
    # density generator X divided by sqrt(3), after rotating a_0 to zero
    if k==l+2: return F(k,2)
    if k==l-2: return F(-k,2)
    return F(0)
def e(n,l,m):
    # first derivative of E, divided by sqrt(3), symmetrized
    v = sum(j(n,m)*b(n,k)*j(k,m)*x(k,l) for k in (l-2,l+2))
    w = sum(j(l,m)*b(l,k)*j(k,m)*x(k,n) for k in (n-2,n+2))
    return -(v+w)
def q(n,m):
    if n==0: return 2*j(2,m)
    return (F(n-2)*j(n-2,m)-F(n+2)*j(n+2,m))/(2*j(n,m))
def universal_lower(m):
    # coefficient after dividing by sqrt(3)
    return min(2*j(2,m), F(2,5)*(2*m-1)*F(10,17)**m)

diag=off=tail=0
for m in range(1,11):
    for n in range(-90,91,3):
        assert e(n,n,m)/j(n,m)**2 == q(n,m)
        diag+=1
        for l in range(n-12,n+13,3):
            if l!=n:
                assert e(n,l,m)==0
                off+=1
    for n in range(-3000,3001,3):
        assert q(n,m)>=universal_lower(m)>0
        tail+=1
# Analytic inequalities used for all real x>=3:
# ((s-1)*x^2 -1)/(1+x^2) >= 4/5*(s-1) iff
# (s-1)*x^2 >= 4*s+1; at x=3 suffices since s>=2.
for s in range(2,202,2):
    assert 9*(s-1)>=4*s+1
# j(n+1)/j(n)>= (10/17)^m iff 17(1+n^2)>=10(1+(n+1)^2).
# difference = 7*n^2-20*n-3=(n-3)*(7*n+1), n>=3.
for n in range(3,10003):
    assert 17*(1+n*n)-10*(1+(n+1)**2)==(n-3)*(7*n+1)>=0
print("diagonal Fourier identities:",diag)
print("off-diagonal Fourier zeros:",off)
print("rational finite-mode lower inequalities:",tail)
print("analytic polynomial inequalities: PASS")
# Low-mode sign choices for the fractional-order extension are independent
# of fractional Fourier weights. Check their edge uniqueness and signs.
edges=signs=frac=0
for N in (3,6,9,30,99,300):
    seen=set()
    for n in range(-N,N+1):
        if n%3: continue
        for k,entry in ((n+2,F(-1 if n+2>0 else 1,2)),
                        (n-2,F(1 if n-2>0 else -1,2))):
            assert n%3==0 and k%3!=0
            edge=tuple(sorted((n,k)))
            assert edge not in seen
            seen.add(edge)
            assert entry*x(k,n)<0
            assert -2*entry*x(k,n)==F(abs(k),2)
            signs+=1
        edges+=2
for s in [F(101,100),F(11,10),F(5,4),F(3,2),F(7,4),F(2),F(5,2),F(3),
          F(7,2),F(4),F(11,2),F(10)]:
    N=3
    while F((N-2)**2)*(s-1)<1 or F(N*N)*(s-1)<2*s:
        N+=1
    for n in range(N+1,N+102):
        for u in (F(n-2),F(n),F(2*n+1,2),F(n+1),F(n+2)):
            assert ((s-1)*u*u-1)>=0
            if n<=u<=n+1:
                assert ((s-1)*u*u-1)/(1+u*u)>=(s-1)/2
            frac+=1
print("fractional low-mode distinct edges/signs:",edges,signs)
print("fractional-order rational derivative inequalities:",frac)
print("all checks PASS")

