#!/usr/bin/env python3
"""High-precision diagnostics for the three-term projective asymptotics."""
from decimal import Decimal as D, getcontext

getcontext().prec = 65
one = D(1)
M0 = D(3).sqrt()/2


def coefficients(m):
    d = (1-m).sqrt()
    b = (3*d+(16-7*d*d).sqrt())/8
    c = b-d
    a = (b*(b+c)).sqrt()
    return a,b,c


a,b,c = coefficients(M0)
A = a*b
tau = b*c/a/(b-c)
L = 2*a*(b+c)
Q = b*b-c*c-2*A*L
B = -(Q+tau*(L*(1-M0)+A))/2
assert D("0.2504437509200") < B < D("0.2504437509202")


def bracket(fn, lo, hi):
    assert fn(lo)<0<fn(hi)
    for _ in range(143):
        mid = (lo+hi)/2
        if fn(mid)<0:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2


def sin(x):
    y,r = x,x
    for k in range(1,22):
        y *= -x*x/((2*k)*(2*k+1))
        r += y
    return r


def cos(x):
    y=r=one
    for k in range(1,22):
        y *= -x*x/((2*k)*(2*k-1))
        r += y
    return r


for exp in range(2,13):
    q = D(10)**exp
    r=q.sqrt()
    k=q+1
    n=q*q+q+1

    def norm(a,b,c):
        return 1-(1+2*b*c)/n+2*a*(b+c)*(1-k/n)/r

    def edge_minus_required(angle_delta):
        M = M0*cos(2*angle_delta)+sin(2*angle_delta)/2
        def matching(m):
            a,b,c=coefficients(m)
            return 1-(1-m)/norm(a,b,c)-M
        m=bracket(matching,D(".65"),D(".96"))
        a,b,c=coefficients(m)
        forward=(-(a*a+2*b*c)/n+2*a*b*(1-k/n)/r
                 -2*a*c*k/(n*r)+(b*b*(2-k*k/n)-c*c*k*k/n)/q)/norm(a,b,c)
        return forward+sin(2*angle_delta)

    angle_delta=bracket(edge_minus_required,-1/r,D(0))
    second_coefficient=q*(angle_delta+A/r)
    assert abs(second_coefficient-B)*r<D(".085")
print(f"Second coefficient {B:.15f}; verified 11 high-precision finite orders.")
