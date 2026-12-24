from fractions import Fraction as F
from math import isqrt
# Exact affine arithmetic: a+bX+cY+R, |R|<=d, -1<=X,Y<=1.
class A:
 __slots__=('a','b','c','d')
 def __init__(self,a=0,b=0,c=0,d=0):
  if isinstance(a,A):self.a,self.b,self.c,self.d=a.a,a.b,a.c,a.d;return
  S=1<<46
  vals=[F(a),F(b),F(c)];ys=[F(round(x*S),S) for x in vals]
  error=F(d)+sum(abs(x-y) for x,y in zip(vals,ys));assert error>=0
  self.a,self.b,self.c=ys;self.d=F(-((-error*S)//1),S)
 @classmethod
 def cast(cls,x):return x if isinstance(x,A)else A(x)
 @classmethod
 def iv(cls,l,u):return cls((l+u)/2,0,0,(u-l)/2)
 @property
 def rad(self):return abs(self.b)+abs(self.c)+self.d
 @property
 def lower(self):return self.a-self.rad
 @property
 def upper(self):return self.a+self.rad
 def __add__(s,t):
  t=A.cast(t);return A(s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d)
 __radd__=__add__
 def __neg__(s):return A(-s.a,-s.b,-s.c,s.d)
 def __sub__(s,t):return s+-A.cast(t)
 def __rsub__(s,t):return A.cast(t)+-s
 def __mul__(s,t):
  t=A.cast(t)
  return A(s.a*t.a,s.a*t.b+t.a*s.b,s.a*t.c+t.a*s.c,abs(s.a)*t.d+abs(t.a)*s.d+s.rad*t.rad)
 __rmul__=__mul__
 def __truediv__(s,t):
  t=A.cast(t);assert t.lower>0
  u=A(1/t.a,-t.b/t.a**2,-t.c/t.a**2,t.d/t.a**2+t.rad**2/(t.a**2*t.lower))
  return s*u
 def __rtruediv__(s,t):return A.cast(t)/s
 def __pow__(s,n):
  assert n>=0
  if n==0:return A(1)
  if n==1:return s
  # exact binomial remainder: n>=2
  from math import comb
  d=n*abs(s.a)**(n-1)*s.d+sum(comb(n,k)*abs(s.a)**(n-k)*s.rad**k for k in range(2,n+1))
  return A(s.a**n,n*s.a**(n-1)*s.b,n*s.a**(n-1)*s.c,d)
 @property
 def lo(self):return self.lower
 @property
 def hi(self):return self.upper

def amax(*a):
 a=[A.cast(x)for x in a];b=max(a,key=lambda x:x.lower)
 if all((b-c).lower>=0 for c in a if c is not b):return b
 return A.iv(max(x.lower for x in a),max(x.upper for x in a))
def amin(*a):return -amax(*[-A.cast(x)for x in a])
def sqrt_lo(x,scale=10**12):return F(isqrt(x.numerator*scale*scale//x.denominator),scale)
def asqrt(x):
 # For x positive, linearize at exact rational approximate root, and use exact identity sqrt(x)=u+(x-u²)/(2u)-(sqrt(x)-u)²/(2u).
 l,u=max(0,x.lower),max(0,x.upper)
 L=sqrt_lo(l);U=sqrt_lo(u)+F(1,10**12)
 if L<=0:return A.iv(L,U)
 q=sqrt_lo(max(F(0),x.a))
 if q<=0:return A.iv(L,U)
 y=q+(x-q*q)/(2*q)
 return A(y.a,y.b,y.c,y.d+max((L-q)**2,(U-q)**2)/(2*q))
def spectrum(n,box):
 a,b,c,d=box
 x=A((a+b)/2,(b-a)/2);y=A((c+d)/2,0,(d-c)/2)
 return [n*x,n*y,n*(1-x-y)]
