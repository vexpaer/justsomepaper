from fractions import Fraction as F
from math import isqrt
from itertools import product
import sympy as S
# rational interval exact arithmetic, sqrt outward by fixed denominator
N=10**38
class I:
 def __init__(self,l=0,h=None):
  a,b=F(l),F(l if h is None else h);self.l,self.h=F(a.numerator*N//a.denominator,N),F(-((-b.numerator*N)//b.denominator),N);assert self.l<=self.h
 def __add__(a,b):
  b=iv(b);return I(a.l+b.l,a.h+b.h)
 __radd__=__add__
 def __neg__(a):return I(-a.h,-a.l)
 def __sub__(a,b):return a+-iv(b)
 def __rsub__(a,b):return iv(b)+-a
 def __mul__(a,b):
  b=iv(b);v=[x*y for x in [a.l,a.h] for y in [b.l,b.h]];return I(min(v),max(v))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=iv(b);assert b.l*b.h>0;return a*I(1/b.h,1/b.l)
 def __rtruediv__(a,b):return iv(b)/a
 def __pow__(a,k):
  assert k>=0
  if k==0:return I(1)
  if k==2:
   l=0 if a.l<=0<=a.h else min(a.l*a.l,a.h*a.h);return I(l,max(a.l*a.l,a.h*a.h))
  return a**(k-1)*a
 def sqrt(a):
  assert a.l>=0
  def q(x):return isqrt(x.numerator*N*N//x.denominator)
  return I(F(q(a.l),N),F(q(a.h)+1,N))
 def __repr__(a):return f'[{float(a.l):.15g},{float(a.h):.15g}]'
def iv(a):return a if isinstance(a,I) else I(a)
def t2(U):
 B=U**2+2*U+2;return (B+(B**2-16*U).sqrt())/(2*U)
def t0(s):return 2*(s**3-s-2)/(s*(s**2-2))
def get_s(t):
 def bisect(v):
  a,b=F(1),F(129,100)
  for _ in range(100):
   m=(a+b)/2
   if t0(m)<v:a=m
   else:b=m
  return a,b
 return I(bisect(t.l)[0],bisect(t.h)[1])
def e2(U,t):
 V=(U+2)*((U**2-2)*t+4)/((U**2+4*U+2)*t-4)
 u=(U+(U**2-4*V).sqrt())/2;v=U-u
 c=((U**2+2*U-2)*t-4)/(2*(U+2));a=(t*u-c*v)/2;b=(t*v-c*u)/2;h=(c*(2-c)/4).sqrt()
 return build(t,2,a,b,c,v*h,u*h,2*h)
def e0(t,s):
 c=t*(1-1/s**2);a=t/(2*s);y=(a*(2-a)).sqrt()
 return build(t,0,a,a,c,y,y,2*y/s)
def build(t,e,a,b,c,h13,h14,h34):
 R=[[t,I(-e),-a,-b],[I(-e),t,-a,-b],[-a,-a,t,-c],[-b,-b,-c,t]]
 Y=[[I(0),I(0),h13,-h14],[I(0),I(0),h13,-h14],[-h13,-h13,I(0),h34],[h14,h14,-h34,I(0)]]
 ell=((t+e)/2).sqrt();x=((t-e)/2).sqrt();r=-a/x;s=-b/x;z=(t-r**2).sqrt();w=(-c-r*s)/z
 X=[[x,I(0)],[x,I(0)],[r,z],[s,w]];k=h13/(x*z)
 return R,Y,[ell,-ell,I(0),I(0)],X,k
def point(U):
 t=t2(I(U));s=get_s(t);return e2(I(U),t)[-1]**2-e0(t,s)[-1]**2
class C:
 def __init__(self,r=0,i=0):self.r,self.i=iv(r),iv(i)
 def __add__(a,b):return C(a.r+b.r,a.i+b.i)
 def __neg__(a):return C(-a.r,-a.i)
 def __sub__(a,b):return a+-b
 def __mul__(a,b):return C(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r)
 def conj(a):return C(a.r,-a.i)
 def div(a,r):return C(a.r/r,a.i/r)
def ldl(H):
 # Hermitian Schur complement, exact diagonal real guaranteed
 piv=[]
 for k in range(len(H)):
  d=H[k][k].r;assert d.l>0,(k,d);piv.append(d)
  for i in range(k+1,len(H)):
   for j in range(i,len(H)):
    v=H[i][j]-(H[k][i].conj()*H[k][j]).div(d)
    if i==j:v=C(v.r,0)
    H[i][j]=v
    H[j][i]=v.conj()
 return piv
def certify(lo,hi):
 L,H=point(lo),point(hi);assert L.h<0<H.l or H.h<0<L.l
 U=I(lo,hi);t=I(t2(I(lo)).l,t2(I(hi)).h);s=get_s(t)
 R,Y,l,X,k=e2(U,t);B,Z,m,V,h=e0(t,s)
 O=[[F(-9,41),F(40,41)],[F(-40,41),F(-9,41)]]
 D=[[ (l[i]*m[j])**2+(1-k**2)*sum(X[i][a]*O[a][b]*V[j][b] for a,b in product(range(2),repeat=2))**2 for j in range(4)] for i in range(4)]
 G=[[C(R[i][j],Y[i][j]) if i<4 and j<4 else C(B[i-4][j-4],-Z[i-4][j-4]) if i>=4 and j>=4 else C(-D[i][j-4]/2) if i<4 else C(-D[j][i-4]/2) for j in range(8)] for i in range(8)]
 A=[[G[i][j]-G[i][7]-G[7][j]+G[7][7] for j in range(7)] for i in range(7)]
 p=ldl(A);print('U',U,'t',t,'s',s,'endpoint k^2 differences',L,H,'LDL pivots',p)
 return t,s,p
certify(F('1.24334666'),F('1.24334667'))
certify(F('1.42830404'),F('1.42830405'))
# algebra checks classification elimination
U,V,t,u,v,e=S.symbols('U V t u v e')
a=(t*u-(t*(u*u+v*v)-2*(t-e))/(2*u*v)*v)/2;b=(t*v-(t*(u*u+v*v)-2*(t-e))/(2*u*v)*u)/2
c=(t*(u*u+v*v)-2*(t-e))/(2*u*v)
P=U*t*t-(U*U+2*U+2)*t+4
symmetric=lambda E:S.symmetrize(S.factor(E),[u,v],formal=True)
diff=S.factor((u*u*a*(2-a)-v*v*b*(2-b))/(u-v)).subs(e,2)
assert S.factor(diff+P.subs(U,u+v)/2)==0
Q=-U**3*t+U**2*V*t+U**2*t*t-2*U**2*t+4*U*V*t-2*U*t+4*U-V**2*t*t-2*V**2*t-2*V*t*t+2*V*t+4*V
sumtest=S.factor(4*(u*u*a*(2-a)+v*v*b*(2-b))-2*u*u*v*v*c*(2-c)).subs(e,2)
assert S.factor(sumtest+2*Q.subs({U:u+v,V:u*v}))==0
N=(U+2)*((U**2-2)*t+4);D=(U**2+4*U+2)*t-4
assert S.factor(S.rem(Q,P,t)-V*(N-D*V)/U)==0
assert S.factor(S.resultant(P,U*U*D-4*N,t)+8*U*U*(U+2)**2*(3*U**3-24*U+32))==0
assert S.factor(S.resultant(P,(U**2+2*U-2)*t-4-4*(U+2),t)+4*(U+2)**2*(U**3+2*U**2-4*U-4))==0
print('exact symbolic classification identities PASS')
# endpoint and range check, 60 exact rational bisections
N=10**38
f=lambda U:U**3+2*U**2-4*U-4
lo,hi=F('1.709'),F('1.710')
assert f(lo)<0<f(hi)
for _ in range(60):
 mid=(lo+hi)/2
 if f(mid)<0:lo=mid
 else:hi=mid
assert t2(I(hi)).h<t0(F(6,5))
print('U_* bracket',I(lo,hi),'t_max',I(t2(I(lo)).l,t2(I(hi)).h))
