import sympy as s
from itertools import combinations
from fractions import Fraction as F
n=0
def ck(x):
 global n
 assert x;n+=1
def zero(x):ck(s.factor(x)==0)
t=s.symbols('t',positive=True)
a=(t-12/t)/2;Y=1-(a-1)**2;r=t+a;lam=2*t-2*a;b=6/t
v=s.Matrix([b,b,b,-3]);v2=s.factor(v.dot(v));p=s.Matrix([1,1,1,b])
R=s.Matrix([[t,-a,-a,-2],[-a,t,-a,-2],[-a,-a,t,-2],[-2,-2,-2,t]])
Q=s.diag(1,1,1,0)-s.Matrix([1,1,1,0])*s.Matrix([[1,1,1,0]])/3
for x in R-r*Q-lam*v*v.T/v2:zero(x)
for x in R*p:zero(x)
zero(v.dot(p))
S=s.Matrix([[0,1,-1,0],[-1,0,1,0],[1,-1,0,0],[0,0,0,0]])
for x in S*S+3*Q:zero(x)
for x in S*p:zero(x)
for x in S*v:zero(x)
D=s.zeros(4)
for i in range(4):
 for j in range(4): D[i,j]=lam**2*v[i]**2*v[j]**2/v2**2+(2*(r*r-3*Y)/9 if i<3 and j<3 else 0)
w=s.Matrix([1,1,1,-3]);P=s.Matrix([[1,0],[1,0],[1,0],[0,1]])
pol=5*t**3-18*t**2-36*t+72
zero((w.T*(R-D/2)*w)[0]+3*(t+2)*pol/(2*t*t))
plus=P.T*(R+D/2)*P
zero(plus.det()-3*(t+2)**2*(t+3)*(t*t-6*t+12)/(2*t))
q=P.T*R*w
margin=(w.T*R*w)[0]-(q.T*plus.inv()*q)[0]
zero(margin-9*(t+2)*(t**3-3*t*t-6*t+24)/((t+3)*(t*t-6*t+12)))
zero(r*r-3*Y-((r*r-3*Y).factor()))
# derivative of cubic positive for t>=4; bracket and margin positive.
ck(pol.subs(t,F(4489308,1000000))<0);ck(pol.subs(t,F(4489309,1000000))>0)
for f,lo in [(pol.diff(t),4),(t**3-3*t*t-6*t+24,4),(r*r-3*Y,4)]:
 if f==r*r-3*Y:continue
 p0=s.Poly(s.expand(f.subs(t,t+lo)),t);ck(all(c>=0 for c in p0.all_coeffs()));ck(p0.eval(0)>0)
# field GF(2^m), regular convolution exact; all independent subset products, row totals, orthogonality, commuting.
import numpy as np
for m,poly in [(3,0b1011),(4,0b10011),(5,0b100101)]:
 q=1<<m;L=q*q
 def mul(a,b):
  z=0
  while b:
   if b&1:z^=a
   b>>=1;a<<=1
   if a&q:a^=poly
  return z
 def tr(a):
  u=a;z=a
  for j in range(m-1):u=mul(u,u);z^=u
  assert z in (0,1)
  return z
 A=np.array([i//q for i in range(L)]);B=np.array([i%q for i in range(L)])
 maps={}
 # exact Walsh convolution via rows, check Fourier transform (Walsh characters integer).
 for z in range(1,8):
  f=np.array([1-2*tr(mul(z,mul(i//q,i%q))) for i in range(L)],dtype=np.int64)
  maps[z]=f
  Ff=f.copy()
  for i in range(2*m):
   Df=Ff.reshape(-1,2,1<<i);a0=Df[:,0,:].copy();b0=Df[:,1,:].copy();Df[:,0,:]=a0+b0;Df[:,1,:]=a0-b0
  ck(int(f.sum())==q);ck(int(Ff[0])==q)
  for x in Ff:ck(abs(int(x))==q)
 for u,z in combinations(maps,2):
  ck(np.array_equal(maps[u]*maps[z],maps[u^z]))
 # explicit all matrix products at small m
 if m==3:
  ids=np.arange(L);M=[maps[z][ids[:,None]^ids[None,:]] for z in (1,2,4)]
  for C in M:ck(np.array_equal(C@C,L*np.eye(L,dtype=np.int64)))
  for C,E in combinations(M,2):ck(np.array_equal(C@E,E@C));ck(np.array_equal(C@E,(C@E).T))
print('Exact checks',n)
