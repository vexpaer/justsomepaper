"""Exact rational certificates for cluster classification and expansion.
No numerical root solving or symbolic CAS is needed.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
checks=0
def check(x):
 global checks
 assert x
 checks+=1

# Equilateral and isosceles residual plane: validate the cosine equation,
# positive real and skew kernels, and the PSD condition of the plane form.
for m in range(1000,4001):
 if m==2000:continue
 t=F(m,1000);x=-F(1,2);q=(4-t)/(3*t)
 check(0<=q<=1)
 check(t*(1-q)*x*x+2*x+t*q==0)
 check(t+2*t*x==0)
 check((1+t*x)**2+t*t*q*(1-x*x)==1)
for m in range(1,2000):
 z=F(m,2000)
 if 2*z*z>1:continue
 x=-z;y=2*z*z-1;t=2+4*z*z/(1+2*z)
 q=x*y/(1+x*y)
 check(2<t and t*t<=8 and 0<=q<=1)
 check((4*z-(t-2))**2==t*t-4)
 check(t*(1-q)*x*x+2*x+t*q==0)
 check(t*(1-q)*y*y+2*y+t*q==0)
 # normalized real Gram and its kernel
 R=[[1,x,y],[x,1,x],[y,x,1]]
 p=[1,2*z,1];check(all(sum(R[i][j]*p[j] for j in range(3))==0 for i in range(3)))
 check(1-x*x>0)
 # skew form divided by the common t*kappa*sin(theta) factor
 J=[[0,1,-2*z],[-1,0,1],[2*z,-1,0]]
 check(all(sum(J[i][j]*p[j] for j in range(3))==0 for i in range(3)))
 check((x==y)==(t==F(5,2)))
 check((1+t*x)**2+t*t*q*(1-x*x)==1)
 check((1+t*y)**2+t*t*q*(1-y*y)==1)
print("Triple classifications: exact gap, modulus, positive dependence and PSD identities PASS")

def matmul(A,B):
 return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def skew(B):
 n=len(B)
 return all(B[i][j]==-B[j][i] for i in range(n) for j in range(n)) and all(sum(r)==0 for r in B)
rng=Random(20261230)
for k in range(3,15):
 for attempt in range(90):
  B=[[0]*k for _ in range(k)]
  # Every generated matrix is an integer combination of directed triangles.
  for _ in range(k*2):
   a,b,c=rng.sample(range(k),3);w=rng.randint(-6,6)
   for i,j in [(a,b),(b,c),(c,a)]:B[i][j]+=w;B[j][i]-=w
  norm=sum(x*x for row in B for x in row)
  if not norm:continue
  check(skew(B))
  # Normalize by sqrt(v), avoiding irrational matrix entries by factoring it.
  v=F(2*k,norm);squares=[[v*x*x for x in row] for row in B]
  b=[sum(r) for r in squares];check(sum(b)==2*k)
  p=[-(x-2)/F(4*k) for x in b] # derivative times sqrt(k)
  check(sum(p)==0)
  A1=[[-x/2 for x in row] for row in squares]
  K=[[(p[i]-p[j])/k for j in range(k)] for i in range(k)]
  KB=matmul(K,B);BK=matmul(B,K);D=[[a-z for a,z in zip(x,y)] for x,y in zip(KB,BK)]
  check(all(D[i][j]==-D[j][i] for i in range(k) for j in range(k)))
  check(sum(v*B[i][j]*D[i][j] for i in range(k) for j in range(k))==0)
  # derivative of C(p) p=0, and first Perron derivative
  for i in range(k):
   check(sum(D[i])+sum(B[i][j]*p[j] for j in range(k))==0)
   check(-2*k*p[i]+sum(A1[i])+1==0)
  t2=F(0)
  for i,j in product(range(k),repeat=2):
   A2=-v*B[i][j]*D[i][j]-squares[i][j]**2/8
   t2+=(A2+A1[i][j]*p[j])/k
  var=sum((x-2)**2 for x in b);fourth=sum(x*x for row in squares for x in row)
  c=fourth/(8*k)-var/(8*k*k)
  check(t2==-c)
  rowvar=sum((squares[i][j]-b[i]/(k-1))**2 for i,j in product(range(k),repeat=2) if i!=j)
  check(8*k*(c-F(1,2*(k-1)))==rowvar+var/(k*(k-1)))
  totalvar=sum((squares[i][j]-F(2,k-1))**2 for i,j in product(range(k),repeat=2) if i!=j)
  check(totalvar==rowvar+var/(k-1));check(c>=F(1,2*(k-1)))
  if k%2==0:
   check(totalvar>=F(4*k,(k-1)**3))
   check(c-F(1,2*(k-1))>=F(1,2*k*(k-1)**3))
 print("k =",k,"circulation, unit-kernel derivative, eigenvalue expansion and parity identities PASS")

for k in range(3,32,2):
 signs=[[0 if i==j else (1 if (j-i)%k<=k//2 else -1) for j in range(k)] for i in range(k)]
 check(skew(signs))
 for m in range(1,50):
  ep=F(m,5000);sig=ep-ep*ep/(2*(k-1));q=2*sig/(k-1)
  check(q==1-(1-ep/(k-1))**2)
  check(2*k*sig==2*k*ep-F(k,k-1)*ep*ep)
  check(F(k-1)*(2-ep/(k-1))==2*(k-1)-ep)
for k in range(4,31):
 for m in range(1,50):
  ep=F(m,5000);t=2*(k-1)-ep;den=t-2*(k-4)
  a=(t-12*F(k-3,den))/2
  check(1<a<2)
  y2=1-(a-1)**2;check(0<y2<1)
  check((t-2*a)*den==12*(k-3))
  # unnormalized positive quotient kernel weights 1 on triangle and 6/den off
  p=6/den
  check(2*a+2*(k-3)*p==t)
  check(6+2*(k-4)*p==t*p)
print("Regular-tournament exact energy and triangle-supported exact quotient constructions PASS")
print("All",checks,"exact assertions PASS")
