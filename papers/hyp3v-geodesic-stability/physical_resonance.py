#!/usr/bin/env python3
"""Exact coefficient and rank certificates over Q(a,b); requires SymPy."""
import sympy as s
a,b=s.symbols('a b', positive=True)
def sh(t): return (t-1/t)/2
def ch(t): return (t+1/t)/2
def cn(x): return s.factor(s.cancel(x))
u,v,w=map(sh,[a,b,a*b]); U,V,W=map(ch,[a,b,a*b])
A=cn(w*(u*U+v*V)-u*v); B=cn(w*(u*u-v*v))
D=cn(A*A-B*B)
X=list(map(cn,[A*u-B*U,-B,-A*v-B*V]))
Z=list(map(cn,[A*U-B*u,A,A*V+B*v]))
K=[u*w,-u*v,v*w]
G=list(map(cn,[-w*X[2],0,w*X[0]]))
L=[[0,u*u,w*w],[u*u,0,v*v],[w*w,v*v,0]]
C=[[0,-U,-W],[-U,0,-V],[-W,-V,0]]
def mat(g,omega_scaled):
 P=s.zeros(3); Q=s.zeros(3)
 for i in range(3):
  for j in range(3):
   if i!=j:
    P[i,j]=cn(g[j]/L[i][j])
    Q[i,j]=cn(-g[j]*C[i][j]/L[i][j])
    P[i,i]+=g[j]*C[i][j]/L[i][j]
    Q[i,i]+=g[j]*C[i][j]/L[i][j]
  P[i,i]=cn(P[i,i]+omega_scaled*Z[i])
  Q[i,i]=cn(Q[i,i]-omega_scaled*Z[i])
 return P,Q
def tr(P,Q):
 return cn(sum(P[i,j]*Q[j,i] for i in range(3) for j in range(3)))
P,Q=mat(K,0); R,S=mat(G,1)
c2=tr(P,Q); print('c2',c2,flush=True)
c1=cn(tr(P,S)+tr(R,Q));print('c1',c1,flush=True)
c0=cn(tr(R,S)+D); print('c0',c0,flush=True)
assert cn(c2-((u*v+3*U*V)**2-(u*u-v*v)**2/w**2))==0
assert cn(c1*c1-4*c2*(c0+D))==0
print('D',D,'center',cn(-c1/(2*c2)),flush=True)
print('A',A,'A+-',cn(A+B),cn(A-B),flush=True)
print('momentum slope',cn(sum(K[i]*Z[i] for i in range(3))),'offset',cn(sum(G[i]*Z[i] for i in range(3))), 'center',cn(sum((G[i]-w*w*K[i])*Z[i] for i in range(3))),flush=True)
T=(R-w*w*P).applyfunc(cn); Y=(S-w*w*Q).applyfunc(cn)
J=(T*Y+D*s.eye(3)).applyfunc(cn)
from itertools import combinations
minors=[cn(J.extract(i,j).det()) for i in combinations(range(3),2) for j in combinations(range(3),2)]; assert minors == [0]*9; assert cn(s.trace(J)-D)==0; print('Nine exact minors and trace check passed.')
assert cn(c1-2*w*w*c2)==0
assert cn(c0-(w**4*c2-D))==0
assert cn(sum(K[i]*Z[i] for i in range(3))-D)==0
assert cn(sum(G[i]*Z[i] for i in range(3))-w*w*D)==0
print('Exact trace coefficients and both momentum coefficients passed.')

# Independently run the real rotating-frame block calculation on the symmetric family.
c,g=s.symbols('c g', nonzero=True)
z=s.Matrix([c,1,c]); w=c*c-1
L=[[0,w,4*c*c*w],[w,0,w],[4*c*c*w,w,0]]
C=[[0,-c,1-2*c*c],[-c,0,-c],[1-2*c*c,-c,0]]
G=[1,g,1]; om=(2*c*g+1)/(2*c*w)
P=s.zeros(3); Q=s.zeros(3)
for i in range(3):
 for j in range(3):
  if i!=j:
   P[i,j]=G[j]/L[i][j]
   Q[i,j]=-G[j]*C[i][j]/L[i][j]
   P[i,i]+=G[j]*C[i][j]/L[i][j]
   Q[i,i]+=G[j]*C[i][j]/L[i][j]
 P[i,i]+=om*z[i]
 Q[i,i]-=om*z[i]
r=s.Matrix([1,-2*c/g,1]); y=s.Matrix([1,-2/g,1])
pcoef=-(4*c*c-1)/(2*c*c*w)
qcoef=-(4*c*c+4*c*g+1)/(2*w)
assert (P*y-pcoef*r).applyfunc(cn)==s.zeros(3,1)
assert (Q*r-qcoef*y).applyfunc(cn)==s.zeros(3,1)
assert cn(s.trace(P*Q)+om**2-pcoef*qcoef)==0
assert cn((pcoef*qcoef).subs({c:s.Rational(7,6),g:-1}))==s.Rational(92160,8281)
assert cn(qcoef.subs(g,-c-1/(4*c)))==0
print('Corrected isosceles physical block identities passed.')

# Exact derivatives of the fixed-momentum isosceles reduced energy.
U, q, d, M = s.symbols('U q d M', real=True)
K = M*M-g*g
N = 4*(g-1)*U+K
B = 4*(g+1)*U-K
EU = 2*g*(s.diff(N,U)/N - s.diff(B,U)/B)+1/U-1/(U-1)
gstar = -c-s.Rational(1,4)/c
def critical(expr):
 return cn(expr.subs({U:c*c,M:2*c+g},simultaneous=True).subs(g,gstar))
assert critical(EU)==0
E2 = (4*c*c-1)/((4*c*c+1)*c**4*(c*c-1)**2)
assert cn(critical(s.diff(EU,U))-E2)==0
assert critical(s.diff(EU,U)*(g*c*c/M)**2/2+g/(2*M*(c*c-1)**2))==0
z0 = 2*c*c-1
zz = z0-2*g*(q-c)
delta = 1+2*(q+d)*(q-d)*zz-(q+d)**2-(q-d)**2-zz**2
assert cn(delta-((zz-1)*(2*q*q-zz-1)-2*(zz+1)*d*d))==0
assert cn(s.diff(delta,q).subs({q:c,d:0})-2*(2*c+g)*(z0-1))==0
print('Degenerate isosceles threshold: exact quartic and Gram derivatives passed.')
