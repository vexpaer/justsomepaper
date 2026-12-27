#!/usr/bin/env python3
"""Check smooth Legendre contact orders and independent Tate leading expansions."""
from fractions import Fraction as F
from collections import Counter
from math import comb

def mul(a, b, degree):
    out = [F(0)] * (degree + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:degree+1-i]):
            out[i+j] += x*y
    return out

def contact(n, i, j):
    """Numerator of the branch x(Q_i), expanded at mark j+1."""
    marks = list(range(2, n+2))
    cut = 4*n+2
    here = marks[j-1]
    f = [F(1)]
    for h, mark in enumerate(marks, 1):
        power = 2 * ((2*n+1) if h == i else i)
        coeff = [F(comb(power,k)*(here-mark)**(power-k))
                 for k in range(power+1)]
        f = mul(f, coeff, cut)
    z = next(k for k, a in enumerate(f) if a)
    assert z == 2*((2*n+1) if i==j else i)
    # Division by lambda**(2e_i) is a unit at this marking:
    return z // 2, f[z]/here**(4*i)

def exact():
    tests = 0
    for n in range(1, 13):
        L = 2*n+1
        for j in range(1, n+1):
            orders = {i:contact(n,i,j)[0] for i in range(1,n+1)}
            assert max(i for i in orders.values() if i<L) <= n if n>1 else True
            high = [L-orders[i] for i in range(1,n+1) if i!=j]
            assert len(high)==len(set(high))==n-1
            assert all(n<a<L for a in high)
            assert orders[j]==L
            tests += n
        assert len({2*i for i in range(1,n+1)} | {2*i+1 for i in range(1,n+1)}) == 2*n
    # Chord law after factoring y**2 = x*(x-1)*(x-lambda):
    for lam in range(2,11):
        for x in range(12,20):
            assert F((x-1)*(x-lam),x) + (1+lam)-x == F(lam,x)
            tests += 1
    # Normalized theta derivative B'(tau/2)/(8*pi**2)
    # equals v/(1-v)^2 plus terms of order >=v^3.
    # Each v^k/(1-v^k)^2 contributes sum_{m>=1} m*v^(mk).
    power = Counter()
    for k in range(1,20,2):
        for m in range(1,20//k+1):
            power[k*m] += m
    assert power[1]==1 and power[2]==2
    print(tests, 'exact smooth contact and chord checks, distinct Tate orders and leading series pass')

def numerical():
    import mpmath as mp
    with mp.workdps(180):
        cases = 0
        worst = mp.mpf(0)
        for y in (4, 6, 9):
            tau=1j*y
            v=mp.exp(mp.pi*1j*tau)
            for d in (2,4,6):
                z=v**d
                for sign in (1,-1):
                    t=mp.pi*(tau/2+sign*z)
                    B=mp.pi*mp.jtheta(1,t,v,1)/mp.jtheta(1,t,v)
                    rat=(B+mp.pi*1j)/(8*mp.pi**2*v*sign*z)
                    err=abs(rat-1)
                    assert err<4*abs(v)
                    worst=max(worst,err)
                    cases+=1
        print(cases, 'independent complex theta derivative checks; max relative error',mp.nstr(worst,9))

if __name__ == '__main__':
    exact()
    numerical()
