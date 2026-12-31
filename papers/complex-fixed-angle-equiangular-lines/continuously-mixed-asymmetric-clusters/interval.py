from fractions import Fraction as F
from math import isqrt
from itertools import product
import json
D=10**30
def fl(x):return x.numerator*D//x.denominator
def ce(x):return -fl(-x)
class I:
 def __init__(self,a,b=None,raw=False):
  if isinstance(a,I):self.l,self.u=a.l,a.u;return
  if raw:self.l,self.u=a,b;return
  self.l=fl(F(a));self.u=ce(F(a if b is None else b))
 def __add__(a,b):
  b=I(b);return I(a.l+b.l,a.u+b.u,True)
 __radd__=__add__
 def __neg__(a):return I(-a.u,-a.l,True)
 def __sub__(a,b):return a+-I(b)
 def __rsub__(a,b):return I(b)+-a
 def __mul__(a,b):
  b=I(b);z=[x*y for x,y in product((a.l,a.u),(b.l,b.u))]
  return I(min(z)//D,-(-max(z)//D),True)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=I(b);assert b.l*b.u>0,(b.l,b.u)
  x=[F(D*v,w) for v,w in product((a.l,a.u),(b.l,b.u))]
  return I(min(x).__floor__(),max(x).__ceil__(),True)
 def __rtruediv__(a,b):return I(b)/a
 def sqrt(a):
  assert a.l>=0
  return I(isqrt(a.l*D),isqrt(a.u*D)+1,True)
 def norm(a):return F(max(abs(a.l),abs(a.u)),D)
 def lo(a):return F(a.l,D)
 def hi(a):return F(a.u,D)
 def __repr__(a):return f'[{float(a.lo()):.12g},{float(a.hi()):.12g}]'
def zero(n,m):return [[I(0) for _ in range(m)] for _ in range(n)]
def eye(n):return [[I(i==j) for j in range(n)] for i in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum((x*y for x,y in zip(a,b)),I(0)) for b in tr(B)] for a in A]
def mscale(A,c):return [[c*x for x in a] for a in A]
def madd(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def chol(A):
 n=len(A);L=zero(n,n)
 for i in range(n):
  for j in range(i+1):
   z=A[i][j]-sum((L[i][k]*L[j][k] for k in range(j)),I(0))
   if i==j:
    assert z.lo()>0;L[i][j]=z.sqrt()
   else:L[i][j]=z/L[j][j]
 return L
def inv_lower(L):
 n=len(L);X=zero(n,n)
 for j in range(n):
  for i in range(j,n):X[i][j]=(I(i==j)-sum((L[i][k]*X[k][j] for k in range(j,i)),I(0)))/L[i][i]
 return X
