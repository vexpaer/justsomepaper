#!/usr/bin/env python3
"""Rank, sign and Jordan checks for rotating/fixed geodesic equilibria over Q(a,b)."""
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

from itertools import permutations
from math import comb
from sympy.polys.fields import field

t=s.symbols('t')
T=cn((u*v+3*U*V)**2-(u*u-v*v)**2/w**2)
gamma=[cn(G[i]+(t-w*w)*K[i]) for i in range(3)]
assert [cn(x-y) for x,y in zip(gamma,[u*w*(t-v*v),u*v*(w*w-t),v*w*(t-u*u)])]==[0]*3
assert cn(X[2]+u*(w*w-v*v))==0
assert cn((D/T).subs(b,a)-u**4)==0
P,Q=mat(gamma,1)
F,*_=field((a,b,t),s.QQ)
def field_det(M):
 f=[[F.from_expr(M[i,j]) for j in range(M.cols)] for i in range(M.rows)]
 out=F.zero
 for p in permutations(range(M.cols)):
  term=F.one
  for i in range(M.rows): term*=f[i][p[i]]
  out+=(-1)**sum(p[i]>p[j] for i in range(M.rows) for j in range(i+1,M.rows))*term
 return cn(out.as_expr())
assert field_det(P)==0
assert cn(field_det(P[:2,:2])+gamma[2]*X[2]**2/(u*u*v*v*w*w))==0
f=s.Poly(-field_det(Q),t)
assert f.degree()==2 and cn(f.nth(2)-D)==0
R=f.nth(1); H=cn(f.nth(0)/D)

# Shift integer numerator coefficients without symbolic evaluation at floats.
def cert_pos(name,expr):
 num,den=s.fraction(s.factor(expr))
 for key,poly in [('numerator',num),('denominator',den)]:
  co={}
  for (i,j),c in s.Poly(poly,a,b).terms():
   assert c.is_Integer
   for m in range(i+1):
    for n in range(j+1):
     co[m,n]=co.get((m,n),0)+int(c)*comb(i,m)*comb(j,n)
  nz=[c for c in co.values() if c]
  assert nz and min(nz)>0,(name,key)
  print(name,key,len(nz),'positive shifted coefficients',flush=True)
cert_pos('D',D)
cert_pos('H',H)
cert_pos('R',R)
cert_pos('discriminant',R**2-4*D**2*H)
cert_pos('left endpoint quotient',cn((D*(D+H*T)**2-R**2*T)/(a*a-b*b)**2))
cert_pos('derivative at left endpoint',R**2*T-4*D**3)

# At a fixed equilibrium P has rank one, while the weighted Q minor is nonzero.
P0,Q0=mat(K,0)
rr=s.Matrix([v*v,w*w,u*u])
ll=s.Matrix([[1/(u*w),-1/(u*v),1/(v*w)]])
assert (P0-rr*ll).applyfunc(cn)==s.zeros(3,3)
assert cn(field_det((s.diag(*K)*Q0)[:2,:2])+u*u*v*v*w*w)==0
assert (Q0*s.ones(3,1)).applyfunc(cn)==s.zeros(3,1)
print('Fixed ranks 1,2 and rotating transverse rank 2 certified.')

# Check the symmetric physical blocks directly, independent of the general chart.
c,g=s.symbols('c g', nonzero=True)
E=c*c-1
M=s.Matrix([[1,0,1],[0,1,0],[-1,0,1]])
L2=[[0,E,4*c*c*E],[E,0,E],[4*c*c*E,E,0]]
C2=[[0,-c,1-2*c*c],[-c,0,-c],[1-2*c*c,-c,0]]
om=(2*c*g+1)/(2*c*E)
p=s.zeros(3);q=s.zeros(3)
for i in range(3):
 for j in range(3):
  if i==j:continue
  G0=[1,g,1]
  p[i,j]=G0[j]/L2[i][j];q[i,j]=-G0[j]*C2[i][j]/L2[i][j]
  p[i,i]+=G0[j]*C2[i][j]/L2[i][j];q[i,i]+=G0[j]*C2[i][j]/L2[i][j]
 p[i,i]+=om*[c,1,c][i];q[i,i]-=om*[c,1,c][i]
p=(M.inv()*p*M).applyfunc(cn);q=(M.inv()*q*M).applyfunc(cn)
assert p[0,:]==s.zeros(1,3) and p[:,0]==s.zeros(3,1)
assert list(q[0,1:])==[0,0] and list(q[1:,0])==[0,0]
assert cn(q[0,0]+(4*c**3*g+3*c*c-1)/(2*c*c*E))==0
assert cn(q[1:,1:].det()-(2*c*g+1)*(4*c*c+4*c*g+1)/(4*c*E**2))==0
assert cn(p[1:,1:].det()+(4*c*c-1)*(2*c*g+1)/(4*c**3*E**2))==0

# Prior Theorem 14 on g=-1. Descartes gives exactly one positive x-root.
x=s.symbols('x')
a0=-1-x
A1=a0**9-s.Rational(5,2)*a0**8-s.Rational(13,4)*a0**7+3*a0**6+s.Rational(9,4)*a0**5+s.Rational(7,16)*a0**4+(a0*a0-s.Rational(1,2))/32
A2=a0**5-a0**4/2-5*a0**3/4+11*a0*a0/8+a0/4+s.Rational(1,8)
p=s.Poly(8*(512*A1+A2),x)
assert list(reversed(p.all_coeffs()))==[3912,9466,-51647,-290902,-626988,-745480,-525312,-216064,-47104,-4096]
assert p.eval(s.Rational(1201807546810,10**12)-1)>0
assert p.eval(s.Rational(1201807546811,10**12)-1)<0
print('Symmetric zero modes and exact earlier-criterion discrepancy interval checked.')
