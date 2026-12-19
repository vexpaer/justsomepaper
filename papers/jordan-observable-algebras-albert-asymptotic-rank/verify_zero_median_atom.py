"""Audit the radial collapse boundary at a balanced, zero-atom median."""
from fractions import Fraction as F
from itertools import product
from math import sqrt

def cosines(w):
    return {(i,j):F(w[3-i-j]**2-w[i]**2-w[j]**2,2*w[i]*w[j])
            for i,j in ((0,1),(0,2),(1,2))}

def value(w,g,t):
    r=[ti/wi for ti,wi in zip(t,w)]
    return sum(w[i]*w[j]*sqrt(max(0,r[i]**2+r[j]**2-2*float(c)*r[i]*r[j]))
               for (i,j),c in g.items())

def minimize1(fun, hi=1., steps=37):
    lo=0.
    for _ in range(steps):
        x=(2*lo+hi)/3; y=(lo+2*hi)/3
        if fun(x) < fun(y): hi=y
        else: lo=x
    return (lo+hi)/2

cases=derivs=0
for a,b,d in product(range(1,28),repeat=3):
    if not a>=max(b,d) or a>=b+d: continue
    w=(a,b,d); g=cosines(w); K=(b+d)**2-a*a
    assert all(-1<c<1 for c in g.values())
    for i in range(3):
        assert sum(w[j]*g[tuple(sorted((i,j)))] for j in range(3) if i!=j)==-w[i]
    q1=b*(b+d+a*g[0,1]); q2=d*(b+d+a*g[0,2])
    assert q1==q2==F(K,2)
    for n in range(17):
        v=F(n,16); z=1-v
        norm_sq=(b*d)**2*(v*v+z*z-2*g[1,2]*v*z)
        if n==8: assert norm_sq==F(b*d*K,4)
        if K<=b*d: assert norm_sq>=q1*q1
        else:
            if n==8: assert norm_sq<q1*q1
        derivs+=1
    cases+=1

numerics=0
for b in range(1,16):
    for a in range(1,2*b):
        w=(a,b,b); g=cosines(w)
        def at_x(x):
            return min((value(w,g,(x,y,1-x-y)) for y in
                        (0.,1-x,minimize1(lambda y:value(w,g,(x,y,1-x-y)),hi=1-x))))
        x=minimize1(at_x,steps=44)
        got=min(at_x(x),at_x(0.),at_x(1.))
        expected=(sqrt(b*b-a*a/4)+sqrt(3)*a/2) if a*a<=3*b*b else 2*b
        assert abs(got-expected)<4e-8,(a,b,got,expected)
        numerics+=1
print(f"PASS: {cases} exact rational balanced Gram triples, {derivs} directional checks, "
      f"{numerics} independently minimized isosceles objectives")
