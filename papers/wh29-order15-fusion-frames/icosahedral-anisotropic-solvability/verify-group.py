from itertools import product
from collections import Counter
from math import gcd
def mm(A,B,p):
 a,b,c,d=A;e,f,g,h=B
 return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def inv(A,p):a,b,c,d=A;return (d%p,-b%p,-c%p,a%p)
def ord(A,p):
 x=A;k=1
 while x!=(1,0,0,1):x=mm(x,A,p);k+=1
 return k
G=[A for A in product(range(5),repeat=4) if (A[0]*A[3]-A[1]*A[2])%5==1]
orders=Counter(ord(A,5) for A in G);assert orders=={1:1,2:1,3:20,4:30,5:24,6:20,10:24}
checks=1
for A in G:
 assert any(mm(mm(B,A,5),inv(B,5),5)==inv(A,5) for B in G)
 checks+=1
for p in (5,11,19,29,31,41,59,61,71):
 for r in (3,4,5):
  if p%r!=r-1 or p==r:continue
  # find a determinant-one matrix of order r via companion matrix
  A=next(A for tr in range(p) if ord((0,p-1,1,tr),p)==r for A in [(0,p-1,1,tr)])
  a,b,c,d=A
  assert ((a-1)*(d-1)-b*c)%p!=0
  assert all((x*(c*x+d*y)-y*(a*x+b*y))%p!=0 for x,y in product(range(p),repeat=2) if x or y)
  checks+=p*p
print('exact group orders, inverse conjugacy and nonsplit quadratic zero tests',checks)
