#!/usr/bin/env python3
"""Exact rational certificates for the corrected rank and deficit claims."""
from fractions import Fraction as F
from math import comb


def log_core(x):
    """Enclose ln(x) for 1<=x<=2 using the atanh series."""
    y = (x-1)/(x+1)
    a = 2*sum(y**(2*j+1)/(2*j+1) for j in range(35))
    b = a+2*y**71/(71*(1-y*y))
    return a, b


def log2(x):
    x = F(x)
    e = 0
    while x < 1:
        x *= 2
        e -= 1
    while x >= 2:
        x /= 2
        e += 1
    a, b = log_core(x)
    c, d = log_core(F(2))
    return e+a/d, e+b/c


def H(p):
    assert sum(p) == 1
    return sum(-x*log2(x)[1] for x in p if x)


def ell(x):
    return log2(x)[0]


# Each recorded rank lower bound uses the minimum marginal entropy.
t = F(137,1000)
p3 = H([F(1,3),F(2,3)])+F(3,4)
q3 = H([2*t,1-4*t,2*t])+(1-6*t)*p3+F(9,2)*t*ell(3)
assert q3 > log2(F(7039,1000))[1]
u = F(57,250)
assert H([u/2,u/2,1-u]) > 1
t4 = F(5,2)-F(3,4)*u
assert t4 > log2(F(502,100))[1]
r = F(7,50)
s = F(1,3)-r
q4 = H([r,2*s,2*r+s])+F(9,4)*r*ell(6)+3*s*t4
assert q4 > log2(F(1215,100))[1]
x,y,z = F(2885,100000),F(49375,100000),F(224275,1000000)
assert 2*x+y+2*z == 1
t5 = min(H([2*x+y,2*z]),H([x+z,y+z,x]))+F(3,2)*x*ell(3)+y*(p3+F(3,4))+F(3,2)*z*ell(6)
q5 = H([F(1,3),F(2,3)])+t5
assert q5 > log2(F(1648,100))[1]
a,b,c,d = [F(v,12000) for v in (100,610,1028,1652)]
m = [2*a+2*b+c,2*b+2*d,2*c+d,2*b,a]
assert sum(i*f for i,f in enumerate(m)) == F(4,3)
w = (H(m)+9*b+F(9,4)*c*ell(6)+3*d*t4)/4
alpha = F(19,50)
alpha_hi = sum(-p*ell(p) for p in (alpha,1-alpha))
assert w > F(9581,10000) > alpha_hi

# For deficit s, rows are the unnormalized coefficients of mixture
# probabilities as a linear function of tilted masses b_d.
data = {
    5: ((F(73,50),F(151,100),30), [
        ((5,0,0), [0,0,0,0,0,3]),
        ((4,1,0), [0,0,0,0,3,0]),
        ((3,2,0), [3,0,0,0,-3,-6]),
        ((3,1,1), [-3,0,0,3,3,6]),
        ((2,2,1), [1,1,1,-2,-2,-2]),
    ]),
    6: ((F(153,100),F(39,25),100), [
        ((6,0,0), [0,0,0,0,0,0,3]),
        ((5,1,0), [0,0,0,0,0,3,0]),
        ((4,2,0), [-2,-2,1,1,4,4,4]),
        ((3,3,0), [-1,-1,-1,2,2,2,2]),
        ((4,1,1), [2,2,-1,-1,-1,-4,-4]),
        ((3,2,1), [2,2,2,-1,-4,-4,-4]),
        ((2,2,2), [0,0,0,0,0,0,0]),
    ]),
    7: ((F(79,50),F(8,5),100), [
        ((7,0,0), [0,0,0,0,0,0,0,3]),
        ((6,1,0), [0,0,0,0,0,0,3,0]),
        ((5,2,0), [-2,-2,1,F(1,2),1,4,4,4]),
        ((4,3,0), [-2,-2,-2,F(3,2),4,4,4,4]),
        ((5,1,1), [2,2,-1,F(-1,2),-1,-1,-4,-4]),
        ((4,2,1), [2,2,2,F(-3,2),-1,-4,-4,-4]),
        ((3,3,1), [1,1,1,F(1,2),-2,-2,-2,-2]),
        ((3,2,2), [0,0,0,F(1,2),0,0,0,0]),
    ]),
}


def times_linear(p, a, b):
    q = [0]*(len(p)+1)
    for j,v in enumerate(p):
        q[j] += a*v
        q[j+1] += b*v
    return q


checks = mixtures = 0
for s,((L,U,N),rows) in data.items():
    stationary = [3*j-s for j in range(s+1)]
    for j in range(s+1):
        assert all(sum(typ.count(j)*c[d] for typ,c in rows) - 3*(j==d)
                   == F(sum(typ.count(j)*c[0] for typ,c in rows)-3*(j==0),-s)*stationary[d]
                   for d in range(s+1))
    cols=[]
    for d in range(s+1):
        p=[1]
        for i in range(d):
            p=times_linear(p,N-i,1)
        for i in range(d,s):
            p=times_linear(p,2*N-s+1+i,2)
        cols.append(p)

    def boundpoly(c, l, u):
        return [sum(c[d]*(l if c[d]>0 else u)**d*cols[d][j] for d in range(s+1))
                for j in range(s+1)]
    tested = [boundpoly([-a for a in stationary],L,L),boundpoly(stationary,U,U)]
    tested += [boundpoly(c,L,U) for typ,c in rows if any(v<0 for v in c)]
    assert all(all(v>0 for v in p) for p in tested)
    checks += sum(map(len,tested))

    for m in range(s,N):
        B=[comb(3*m-s,m-d) for d in range(s+1)]
        low,hi=F(0),F(2)
        def E(z):
            return sum(c*v*z**d for d,(c,v) in enumerate(zip(stationary,B)))
        assert E(low)<0<E(hi)
        for _ in range(45):
            mid=(low+hi)/2
            if E(mid)<0:
                low=mid
            else:
                hi=mid
        for typ,c in rows:
            if any(v<0 for v in c):
                assert sum(c[d]*B[d]*(low if c[d]>0 else hi)**d for d in range(s+1))>0
        mixtures += 1

print(f'Rank witnesses 5/5; {checks} positive tail coefficients; '
      f'{mixtures} finite deficit cases; all mixture identities verified.')
