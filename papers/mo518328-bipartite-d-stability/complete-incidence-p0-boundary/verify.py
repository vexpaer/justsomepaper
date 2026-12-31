"""Exact rational checks for complete-incidence D-stability."""
import sympy as s
from itertools import combinations
from random import Random
Q=s.Rational; rng=Random(518328)
checks=0
def check(x):
 global checks
 assert x;checks+=1
rho=Q(4,5);g=Q(999,1000);u=[1,rho];v=[1,Q(1,5)]
def matrix(r,g,u,v):
 m,n=len(u),len(v);w=u+v
 return s.Matrix(m+n,m+n,lambda i,j: 1 if i==j else (r if (i<m)==(j<m) else -g*w[i]))
B=matrix(rho,g,u,v)
def smax(w,r):
 return max(sum(t)/(1-r+r*k) for k in range(1,len(w)+1) for t in combinations(w,k))
def detE(k,r):return (1-r)**(k-1)*(1-r+r*k) if k else 1
def formula(r,g,u,v):
 a=1-r
 return detE(len(u),r)*detE(len(v),r)*(1-g*g*(sum(u)/(a+r*len(u)))*(sum(v)/(a+r*len(v)))) if u and v else detE(len(u)+len(v),r)
def minors(M,r,g,u,v):
 out=[]
 m=len(u);n=len(v)
 for l in range(1,m+n+1):
  for ix in combinations(range(m+n),l):
   p=M.extract(ix,ix).det();q=formula(r,g,[u[i] for i in ix if i<m],[v[i-m] for i in ix if i>=m])
   check(p==q);out.append(p)
 return out
def rh(M):
 a,b,c,d=(-M).charpoly().all_coeffs()[1:];d2=a*b-c;d3=a*b*c-c*c-a*a*d
 return (a,b,c,d),d2,d3
ms=minors(B,rho,g,u,v);check(min(ms)==Q(17991,25000000));check(smax(u,rho)==smax(v,rho)==1)
coef,d2,d3=rh(B);check(all(x>0 for x in coef));check(d2>0 and d3>0)
D=s.diag(80,12,2000,1);coef2,d22,d32=rh(D*B)
check(all(x>0 for x in coef2));check(d22>0);check(d32==Q(-5523361806994333760052,152587890625))
print('P matrix min principal minor',min(ms))
print('unscaled quartic coefficients',coef,'Delta2, Delta3',d2,d3)
print('scaled quartic coefficients',coef2,'Delta2, Delta3',d22,d32)
# Extension weights 1/10. Exact principal determinant reduction checked for random small sizes.
for _ in range(100):
 m,n=rng.randint(1,3),rng.randint(1,3);r=Q(rng.randint(0,9),10);g=Q(rng.randint(1,10),10)
 u0=[Q(rng.randint(1,15),10) for _ in range(m)];v0=[Q(rng.randint(1,15),10) for _ in range(n)]
 mm=minors(matrix(r,g,u0,v0),r,g,u0,v0)
 a=smax(u0,r);b=smax(v0,r)
 check((min(mm)>=0)==(g*g*a*b<=1));check((min(mm)>0)==(g*g*a*b<1))
 for w,beta in [(u0,a),(v0,b)]:
  check(sum(max(0,x-beta*r) for x in w)<=beta*(1-r))
# Check transfer formula and quadrant bound for rational complex z and positive d.
for _ in range(500):
 k=rng.randint(1,5);r=Q(rng.randint(0,9),10);a=1-r
 w=[Q(rng.randint(1,20),10) for _ in range(k)];d=[Q(rng.randint(1,20),10) for _ in range(k)]
 z=Q(rng.randint(0,10),10)+s.I*Q(rng.randint(1,20),10)
 x=[s.simplify(a*t/(a*t+z)) for t in d]
 beta=smax(w,r);num=s.expand(sum(t*y for t,y in zip(w,x)));den=s.expand(a+r*sum(x));val=s.simplify(num/den)
 check(s.re(num)<=beta*s.re(den));check(s.re(num)>0 and s.im(num)<=0 and s.re(den)>0 and s.im(den)<=0)
 if s.im(val)>=0: check(s.re(val)**2+s.im(val)**2<=beta**2)
 # independent special small direct inverse checks
 if k<=2:
  A=a*s.eye(k)+r*s.ones(k);dd=s.diag(*d);direct=(s.ones(1,k)*(dd*A+z*s.eye(k)).inv()*dd*s.Matrix(w))[0]
  check(s.simplify(val-direct)==0)
for m in range(2,6):
 for n in range(2,6):
  check(smax(u+[Q(1,10)]*(m-2),rho)==1);check(smax(v+[Q(1,10)]*(n-2),rho)==1)
print('Total exact assertions',checks)
