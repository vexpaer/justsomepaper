from sympy import symbols,QQ,simplify
from math import factorial
Z=symbols('Z');tau=symbols('tau');F=QQ.frac_field(Z);z=F.gens[0];zero=F.zero;one=F.one
class P:
 def __init__(self,d=None):self.d={k:F.convert(v) for k,v in (d or {}).items() if v}
 def __add__(self,o):
  if not isinstance(o,P):o=P({(0,0,0,0):F.convert(o)})
  q=self.d.copy()
  for k,v in o.d.items():q[k]=q.get(k,zero)+v
  return P(q)
 __radd__=__add__
 def __neg__(self):return P({k:-v for k,v in self.d.items()})
 def __sub__(self,o):return self+-o if isinstance(o,P) else self+(-F.convert(o))
 def __rsub__(self,o):return -self+o
 def __mul__(self,o):
  if not isinstance(o,P):return P({k:v*F.convert(o) for k,v in self.d.items()})
  q={}
  for k,v in self.d.items():
   for l,w in o.d.items():
    m=tuple(a+b for a,b in zip(k,l));q[m]=q.get(m,zero)+v*w
  return P(q)
 __rmul__=__mul__
 def __truediv__(self,o):return self*(one/F.convert(o))
 def __pow__(self,e):
  out=P({(0,0,0,0):one})
  for _ in range(e):out*=self
  return out
 def swap(self):return P({(j,b,i,a):v for (i,a,j,b),v in self.d.items()})
 def int_u(self):
  q={}
  for (i,a,j,b),v in self.d.items():
   if b==0:
    k=(i,a,j+1,0);q[k]=q.get(k,zero)+v/F.convert(j+1)
   else:
    for l in range(j+1):
     k=(i,a,j-l,b);q[k]=q.get(k,zero)+v*F.convert((-1)**l*factorial(j))/F.convert(factorial(j-l)*(2*b)**(l+1))
  return P(q)
 def eval_u(self,pt):
  q={}
  for (i,a,j,b),v in self.d.items():
   if pt=='t':k=(i+j,a+b,0,0);c=v
   elif pt==1:k=(i,a,0,0);c=v*z**b
   elif pt==0:
    if j:continue
    k=(i,a,0,0);c=v
   q[k]=q.get(k,zero)+c
  return P(q)
 def definite_t(self):
  x=self.swap().int_u();d=x.eval_u(1)-x.eval_u(0)
  assert all(k==(0,0,0,0) for k in d.d)
  return d.d.get((0,0,0,0),zero)
def tri(f):
 a=f.int_u();return (a.eval_u(1)-a.eval_u('t')).definite_t()
def row(f):
 a=f.int_u();b=f.swap().int_u();return a.eval_u(1)-a.eval_u('t')+b.eval_u('t')-b.eval_u(0)
a=P({(0,-1,0,0):z/(z+1),(0,1,0,0):one/(z+1)})
b=P({(0,-1,0,0):-z/(z+1),(0,1,0,0):one/(z+1)})
A=a;B=b;E=a.swap();FF=b.swap();X=A+FF;Y=B-E;K0=A*X-E*Y;K1=A*Y-E*X
t=(z-1)/(z+1);sh=one-t*t
I2=tri(X**2+Y**2)
C0=X**2+Y**2-2*I2;C1=2*X*Y;g=row(C0)
h4=2*tri(C0**2+C1**2)-(g*g).definite_t()
norm=-32*t*I2
ell0=2*C0-g-g.swap()+4*K0;ell1=2*C1+4*K1;ebar=2*tri(ell0);k=row(ell0)
L1=ell1.int_u();L2=ell1.swap().int_u()
mt=(L1.eval_u(1)-L1.eval_u('t')-L2.eval_u('t')+L2.eval_u(0))/2
Lcorr=tri((ell0-ebar)**2+ell1**2)/2+((k-ebar)**2).definite_t()/2-2*(mt*mt).definite_t()
qdd=-F.convert(3)/4+t/4+t**3/2+3*t*t/4;J=(t-sh)/2
quad=F.convert(8)/3*sh-24*t-16*J+48*t*t+16*qdd
lp=-(-a*((1+b)**2+(-t-a)**2)+2*(1+b)*(-t-a)).definite_t()
cubic=-8*lp+tri(16*(t*(X**2+Y**2)+(B-FF)*X*Y+K0*(6*t-A-E)+K1*(B-FF)))
h2=quad+cubic+h4+norm-Lcorr;coef=h2/2+20*t-8*sh
for name,v in [('I2',I2),('quad',quad),('cubic',cubic),('h4',h4),('norm',norm),('Lcorr',-Lcorr),('h2',h2),('coefficient',coef)]:
 print(name,'Z:',v.as_expr(),'tau:',simplify(v.as_expr().subs(Z,(1+tau)/(1-tau))),flush=True)
expected=[
 tau**2+2*tau-1,
 8*tau**3+148*tau**2/3-28*tau-4/QQ(3),
 128*tau**3/3+128*tau**2-80*tau-16,
 -9*tau**4/2-5*tau**3/2+10*tau**2+23*tau/2-13/QQ(2),
 32*tau*(-tau**2-2*tau+1),
 11*tau**4/2+421*tau**3/6+42*tau**2-165*tau/2-1/QQ(2),
 tau**4+259*tau**3/3+496*tau**2/3-147*tau-73/QQ(3),
 tau**4/2+259*tau**3/6+272*tau**2/3-107*tau/2-121/QQ(6)
]
for exact,want in zip([I2,quad,cubic,h4,norm,-Lcorr,h2,coef],expected):
 assert simplify(exact.as_expr().subs(Z,(1+tau)/(1-tau))-want)==0
print('PASS eight exact rational-function coefficient identities')
