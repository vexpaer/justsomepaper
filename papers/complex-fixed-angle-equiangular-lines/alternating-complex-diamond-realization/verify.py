import sympy as s
from fractions import Fraction as F
n=0
def ck(x):
 global n
 assert x;n+=1
def zero(x):ck(s.simplify(x)==0)
t,b=s.symbols('t b',positive=True)
a=t*b/2;y2=1-(a-1)**2;k2=4*y2/(t*(t+2))
lam=2*t-2;v=s.Matrix([b,b,-1,-1]);p=s.Matrix([1,1,b,b]);u=s.Matrix([t+2,t+2,t,t]);w=s.Matrix([1,1,-1,-1])
R=s.Matrix([[t,-2,-a,-a],[-2,t,-a,-a],[-a,-a,t,0],[-a,-a,0,t]])
Y=s.Matrix([[0,0,1,-1],[0,0,-1,1],[-1,1,0,0],[1,-1,0,0]])
Q=s.Matrix([[1,0],[-1,0],[0,1],[0,-1]])/s.sqrt(2)
J=s.Matrix([[0,1],[-1,0]])
O=(s.eye(2)+J)/s.sqrt(2)
def red(x):
 z=s.cancel(x)
 num,den=s.fraction(z)
 return s.factor(s.rem(num,t*b*b-t+2,b)/s.rem(den,t*b*b-t+2,b))
for x in R*p:zero(red(x))
for x in Y*p:zero(x)
for x in Y*v:zero(x)
for x in Q.T*Y*Q-2*J:zero(x)
for x in R-Q*s.diag(t+2,t)*Q.T-lam*v*v.T/v.dot(v):zero(red(x))
for x in O.T*O-s.eye(2):zero(x)
for x in O*J-J*O:zero(x)
D=lam**2*v.applyfunc(lambda x:x*x)*v.applyfunc(lambda x:x*x).T/v.dot(v)**2+(1-k2)*u*u.T/8
zero(red((w.T*R*w)[0]-(4*(t-1)+8*a)))
zero(red(lam**2*(w.dot(v.applyfunc(lambda x:x*x)))**2/v.dot(v)**2-4))
zero((1-k2)*w.dot(u)**2/8-2*(1-k2))
zero(red((w.T*(R-D/2)*w)[0]-(4*t-7+8*a+k2)))
# Weighted decomposition between line and plane.
for P in (s.diag(1,1,b,b),s.diag(1,1,0,0),s.diag(0,0,1,1)):
 for x in Q.T*P*v:zero(x)
# rational parametrization by b, t=2/(1-b^2), a=b/(1-b^2); exact signs
for q in range(2,101):
 for p0 in range(1,q):
  B=F(p0,q);T=2/(1-B*B);A=B/(1-B*B)
  if not (4<T and A<2):continue
  yy=1-(A-1)**2;kk=4*yy/(T*(T+2))
  ck(yy>0);ck(0<kk<1);ck(T*(T-2)==4*A*A);ck(4*T-7+8*A+kk>0)
print("Exact checks:",n)
