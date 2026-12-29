"""Exact rational checks of the cycle projection, expansion and localization inequalities."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from math import isqrt
import sympy as sp
checks=0
def check(b):
 global checks
 assert b
 checks+=1
def qstar(k):
 m=k-2;r=F(m,k)
 return 2*(r*r+F(2,m*k*k))-(2*F((k-1)**2,k*k)+F(4,m*k*k))/k
def edge_flow(k,rng,omit=None):
 e=list(combinations(range(k),2));x=dict.fromkeys(e,0)
 for _ in range(3*k):
  i,j,h=rng.sample(range(k),3)
  c=rng.randint(-5,5)
  cyc=[(i,j),(j,h),(h,i)]
  if omit in [tuple(sorted(z)) for z in cyc]:continue
  for a,b in cyc:x[tuple(sorted((a,b)))]+=c*(1 if a<b else -1)
 return x
def rows(x,k):
 b=[0]*k
 for (i,j),v in x.items():b[i]+=v*v;b[j]+=v*v
 return b
def divergence(x,k):
 d=[0]*k
 for (i,j),v in x.items():d[i]+=v;d[j]-=v
 return d
def inner(x,y):return sum(x[e]*y[e] for e in x)
def quartic(x,k):return 2*sum(v**4 for v in x.values())-sum(v*v for v in rows(x,k))/k
rng=Random(20261230)
for k in range(7,101):
 m=k-2;rho=F(m,k);Q=qstar(k)
 if k==7:
  z=F(77,200);s=rho*(1-z)
  check(Q==F(202,245));check(Q-(2*s-2*s*s/k)==F(289,274400))
  check(F(487,1000)**2>z*(1-z))
  check(-(2-z)*Q+F(12,m*k)*(1-z)+F(8,k)*F(487,1000)+2*rho*z==F(-173,12250))
 else:
  check(Q>=F(15,16));check(Q>=F(5,4)*rho);check(1-Q/(2*rho)<=F(3,8))
  check(-(F(13,8))*F(15,16)+F(1,4)+F(1,2)+F(3,4)==F(-3,128))
 # unnormalized fan; its central coordinate is m, all small coordinates ±1
 u=dict.fromkeys(combinations(range(k),2),0);u[0,1]=m
 for j in range(2,k):u[0,j]=-1;u[1,j]=1
 nrm=inner(u,u)
 check(nrm==m*k);check(divergence(u,k)==[0]*k)
 check(F(quartic({e:F(v) for e,v in u.items()},k),nrm*nrm)==Q)
 b=rows(u,k)
 check(b[0]==m*m+m and b[1]==b[0])
 check(all(t==2 for t in b[2:]))
 # For exact rational flow samples, verify the projection bound and all penalty
 # cancellation identities before normalizing. Remove the central projection.
 for _ in range(20):
  w=edge_flow(k,rng);check(divergence(w,k)==[0]*k)
  L=inner(w,w)
  if L==0:continue
  check(max(t*t for t in w.values())<=rho*L)
  # v= w - w_12/m * u; use integral rescaled v.
  v={e:m*w[e]-w[0,1]*u[e] for e in u};check(v[0,1]==0)
  check(divergence(v,k)==[0]*k);check(inner(u,v)==0)
  check(sum(u[e]**3*v[e] for e in u)==0)
  d=[F(0)]*k
  for (i,j) in u:d[i]+=u[i,j]*v[i,j];d[j]+=u[i,j]*v[i,j]
  check(sum(bi*di for bi,di in zip(b,d))==0)
  W=inner(v,v)
  check(sum(u[e]**2*v[e]**2 for e in u)<=W)
  check(sum(t**4 for t in v.values())<=rho*W*W)
  check(sum(u[e]*v[e]**3 for e in u)**2<=rho*W**3)
  # Exact quartic comparison on rational sphere by homogeneous scaling:
  R=F(quartic({e:F(t) for e,t in w.items()},k),L*L)
  s=F(w[0,1]**2,L);z=1-s/rho
  if z<=F(3,8) and k>=8:check(R<=Q-F(3,128)*z)
  if k==7 and z<=F(77,200):check(R<=Q-F(173,12250)*z)
# Force many near-fan rational vectors for direct quantitative replay.
for k in range(7,31):
 m=k-2;rho=F(m,k);Q=qstar(k)
 u=dict.fromkeys(combinations(range(k),2),0);u[0,1]=m
 for j in range(2,k):u[0,j]=-1;u[1,j]=1
 for _ in range(100):
  w=edge_flow(k,rng,omit=(0,1))
  v={e:100*u[e]+w[e] for e in u};L=inner(v,v);z=1-F(v[0,1]**2,L)/rho
  R=F(quartic({e:F(t) for e,t in v.items()},k),L*L)
  if k==7:
   check(z<=F(77,200));check(R<=Q-F(173,12250)*z)
  else:
   check(z<=F(3,8));check(R<=Q-F(3,128)*z)
# Six-coordinate localization and sharpened cubic certificate.
k=6;m=4;rho=F(2,3);Q=qstar(k);z0=F(9,40)
check(Q==F(49,72))
s0=F(31,60)
check(F(2,3)-F(1,9)<Q)
check(2*(2*F(5,12)**2+(1-2*F(5,12))**2)-F(1,9)==F(23,36))
check(2*(s0*s0+(F(5,6)-s0)**2+F(1,36))-F(1,9)==F(611,900)<Q)
check(1-s0/rho==z0)
check(F(1,72)<F(1,64))
check(F(418,1000)**2>z0*(1-z0))
check(-(2-z0)*Q+F(1,2)*(1-z0)+F(418,1000)+F(4,3)*z0==F(-7379,72000))
x1,x2,x3=sp.symbols('x1 x2 x3');x4=-x1-x2-x3
check(sp.expand(sum(x**3 for x in (x1,x2,x3,x4))-3*(x1+x2)*(x1+x3)*(x1+x4))==0)
check(sp.expand((x1+x2)**2+(x1+x3)**2+(x1+x4)**2-sum(x*x for x in (x1,x2,x3,x4)))==0)
# Five-point local cap: cubic bound, row penalty, and strict loss.
k=5;m=3;rho=F(3,5);Q=qstar(k);z0=F(1,6)
check(Q==F(38,75));check(1-F(1,2)/rho==z0)
check(F(64,90)<F(17,20)**2);check(F(373,1000)**2>z0*(1-z0))
check(F(4,5)-F(2,5)*F(14,15)==F(32,75))
check(-(2-z0)*Q+F(32,75)*(1-z0)+F(17,20)*F(373,1000)+F(6,5)*z0==F(-3377,60000))
# Symbolic scalar implicit equation and derivative.
m,b,t=sp.symbols('m b t', positive=True)
d=t-2*(m-1);a=t-2*m*b*b/d
expr=a*(2-a)-4*m*m*b**3*(2-b)/d**2
check(sp.simplify(expr.subs({b:2,t:2*(m+1)}))==0)
check(sp.simplify(sp.diff(expr,b).subs({b:2,t:2*(m+1)})-(4*m+2*m*m))==0)
print('PASS',checks,'exact rational/integer/symbolic assertions')
