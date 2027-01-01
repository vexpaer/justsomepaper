from itertools import product
from math import factorial
p=19;h=pow(2,-1,p)
Z=(0,18,1,18); T=(2,12,7,14); J=(0,18,1,0); K=(1,0,0,18)
I=(1,0,0,1)
def mm(A,B):
 a,b,c,d=A;e,f,g,h=B
 return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def pw(A,n):
 r=I
 for _ in range(n):r=mm(r,A)
 return r
def neg(A):return tuple(-x%p for x in A)
JJ=mm(J,K)
assert pw(Z,3)==I and pw(T,3)==neg(Z) and pw(T,9)==neg(I) and pw(T,18)==I
assert mm(T,Z)==mm(Z,T)
assert pw(JJ,2)==I and mm(mm(JJ,Z),JJ)==pw(Z,2) and mm(mm(JJ,T),JJ)==pw(T,17)
for A in [Z,T,J]:
 a,b,c,d=A
 assert (a*d-b*c)%p==1
 s=h*pow(b,-1,p)
 for v,w,x,y in product(range(p),repeat=4):
  v2,w2=(a*v+b*w)%p,(c*v+d*w)%p
  lhs=s*(d*x*x-2*x*(y+v)+a*(y+v)**2)+h*v*w+w*y
  rhs=h*v2*w2+w2*(x-v2)+s*(d*(x-v2)**2-2*(x-v2)*y+a*y*y)
  assert (lhs-rhs)%p==0
 print(A,p**4,'covariance checks')
assert 2**70*10**40 < factorial(70)
assert 2**71*10**40 < factorial(71)
print('Group relations, 390963 exponent identities and Taylor-tail guards passed')
