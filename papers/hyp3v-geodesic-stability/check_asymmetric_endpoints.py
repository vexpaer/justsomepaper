#!/usr/bin/env python3
"""Exact rational-function certificate for the two geodesic threshold cubics."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

F, a, b = field("a,b", QQ)
X, Y = a*a, b*b
U, V, W = (a-1/a)/2, (b-1/b)/2, (a*b-1/(a*b))/2
cu, cv, cw = (a+1/a)/2, (b+1/b)/2, (a*b+1/(a*b))/2
sh, ch = (U,V,W), (cu,cv,cw)
A, B = U*W*cu+V*W*cv-U*V, W*(U*U-V*V)
D = A*A-B*B
A1 = X*X*Y*Y-X*Y*Y-X*Y+Y*Y-Y+1
A2 = X*X*Y*Y-X*X*Y+X*X-X*Y-X+1
T0 = (X*Y+X+1)*(X*Y+Y+1)
Q = A1*A2/(16*X*Y*T0)
assert Q == D*X*Y/T0

class Pair:
    """Exact computation in F[e] / (e^2-Q)."""
    def __init__(self, x=0, y=0):
        self.x, self.y = F(x), F(y)
    def __add__(self, other):
        if not isinstance(other, Pair):
            other = Pair(other)
        return Pair(self.x+other.x,self.y+other.y)
    __radd__ = __add__
    def __neg__(self):
        return Pair(-self.x,-self.y)
    def __sub__(self, other):
        return self+(-other)
    def __mul__(self, other):
        if not isinstance(other, Pair):
            other = Pair(other)
        return Pair(self.x*other.x+Q*self.y*other.y,self.x*other.y+self.y*other.x)
    __rmul__ = __mul__

ell = Pair(0,1)
x1, x2, x3 = A*U-B*cu, -B, -A*V-B*cv
assert x1 == V*V*(a*a*b-1/(a*a*b))/2
assert x3 == -U*U*(a*b*b-1/(a*b*b))/2
g1,g2,g3 = Pair(-V*V,1)*(U*W), Pair(W*W,-1)*(U*V), Pair(-U*U,1)*(V*W)
assert (g1-(Pair(-W*W,1)*(U*W)+Pair(-W*x3))).x == 0
assert (g3-(Pair(-W*W,1)*(V*W)+Pair(W*x1))).x == 0
tot = g1*x1+g2*x2+g3*x3
assert tot.x == tot.y == 0
P = g1*g2*g3
r = (-g3*x3,-g1*x1,g2*x2)
q = (-x3,-x1,x2)
E = sum((Pair(s,-(s*s+2)/s**3)*r[i]*r[i]*q[i] for i,s in enumerate(sh)), Pair())
R2 = sum((r[i]*(q[i]*ch[i]) for i in range(3)),Pair())
J = sum((Pair(1,1/sh[i]**2)*(q[i]*ch[i]) for i in (1,2)),Pair())
H3 = r[0]*ell*E-P*R2*J*3
pref = (3*(X-1)**5*(X-Y)*(Y-1)**4*(X*Y-1)**4*(X*Y*Y-1)**2*
        (X*X*Y-1)*A1*A2/(2**24*X**10*Y**9*T0**2))

def small(x,y):
    B0=x**6*y**3+3*x**5*y**4-4*x**5*y**3+2*x**5*y**2+x**5*y-4*x**4*y**4-x**4*y**3-8*x**4*y**2-4*x**4*y+3*x**3*y**4-x**3*y**3+24*x**3*y**2-x**3*y+3*x**3-4*x**2*y**3-8*x**2*y**2-x**2*y-4*x**2+x*y**3+2*x*y**2-4*x*y+3*x+y
    B1=3*x**4*y**3+2*x**4*y**2+x**3*y**4-2*x**3*y**3+2*x**3*y**2+3*x**3*y-2*x**2*y**3-14*x**2*y**2-2*x**2*y+3*x*y**3+2*x*y**2-2*x*y+x+2*y**2+3*y
    K=x**3*y**2+x**3*y-x**2*y**2-2*x**2*y+x**2+x*y**2-2*x*y-x+y+1
    return B0,B1,K

p0,p1,k=small(X,Y)
assert H3.x == pref*p0 and H3.y == -pref*4*X*p1
assert Q-U**4 == -(X-Y)*(X*X*Y-1)*k/(16*X*X*Y*T0)
assert Q-V**4 == (X-Y)*(X*Y*Y-1)*small(Y,X)[2]/(16*X*Y*Y*T0)
R,x,y = ring("x,y",QQ)
a1 = x*x*y*y-x*y*y-x*y+y*y-y+1
a2 = x*x*y*y-x*x*y+x*x-x*y-x+1
t0 = (x*y+x+1)*(x*y+y+1)
p0,p1,k = small(x,y)
assert y*t0*p0**2-x*a1*a2*p1**2 == (x*y*y-1)**2*(x-y)**3*(x*x*y-1)**3*k
for pol in (a1,a2,k):
    assert all(c>0 for c in pol.compose([(x,1+x),(y,1+y)]).coeffs())
print("Both asymmetric endpoint cubics are nonzero: exact norm and sign identities passed.")
