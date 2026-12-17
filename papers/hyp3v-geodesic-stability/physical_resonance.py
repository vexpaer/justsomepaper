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
