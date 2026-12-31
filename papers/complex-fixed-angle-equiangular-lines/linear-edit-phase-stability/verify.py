"""Exact rational support for weighted-resolvent cut identities,
transport to alternating scores and the incidence expansion."""
from itertools import combinations
from random import Random
import sympy as sp
R=sp.Rational;rng=Random(20261231);counts={}
def check(cond,tag,number=1):
 assert cond,tag
 counts[tag]=counts.get(tag,0)+number
def dot(a,b):return (a.T*b)[0]
def skew(n):return sp.Matrix(n,n,lambda i,j: (1 if j>i else (-1 if j<i else 0)))
def test(T):
 n=T.rows;one=sp.ones(n,1);z=(sp.eye(n)-T/n).inv()*one;q=sum(z)/n
 check(dot(z,z)==sum(z) and q<1 and all(x>0 for x in z),'resolvent',n+2)
 ix=sorted(range(n),key=lambda i:-z[i]);T=T.extract(ix,ix);z=z.extract(ix,[0]);p=[x/(n*q) for x in z];t=[0]
 for x in p:t.append(t[-1]+x)
 fpre=R(0);DD=[R(0)]
 for k in range(1,n+1):
  fpre+=p[k-1]*z[k-1];a=t[k]+q*t[k]*(1-t[k]);D=a-fpre
  w=2*q*sum(p[i]*p[j] for i in range(k)for j in range(k,n) if T[i,j]<0)
  check(D==w and D>=0,'weighted cut',2);DD.append(D)
 intD=R(0);err=R(0);intg2=1+q*q/3;intf2=dot(z,sp.diag(*p)*z)
 for i in range(n):
  a=1+q-2*q*t[i]-z[i]
  intD+=DD[i]*p[i]+a*p[i]**2/2-q*p[i]**3/3
  err+=a*a*p[i]-2*q*a*p[i]**2+4*q*q*p[i]**3/3
 check(intg2-intf2>=err and intg2-intf2>=2*q*intD,'majorization identities',2)
 check(intD>=sum(p[i]*(DD[i]+DD[i+1])/2 for i in range(n)),'concave interpolant')
 check(sum(1/z[i]*p[i] for i in range(n))==1/q,'reciprocal exact')
 for a in range(n):
  check(1-q<=z[a]<=1+q,'bounds')
 return ix
for n in (4,6,8,10,12):
 # exact transitive profile
 T=skew(n);rr=R(n-1,n+1);qstar=(1-rr**n)/(1+rr**n)
 z=(sp.eye(n)-T/n).inv()*sp.ones(n,1)
 check(all(z[i]==R(n,n+1)*(1+qstar)*rr**i for i in range(n)),'geometric profile',n)
 test(T)
 for _ in range(20):
  T=sp.zeros(n)
  for i,j in combinations(range(n),2):T[i,j]=rng.choice([-1,1]);T[j,i]=-T[i,j]
  test(T)
 # almost-regular S via regular cyclic deletion and score-preserving triangle reversals
 S=sp.Matrix(n,n,lambda i,j:0 if i==j else (1 if 0<(j-i)%(n+1)<=n//2 else -1))
 for _ in range(12):
  d=S*sp.ones(n,1);D=sp.diag(*d);T=D*S*D
  check(T*d==sp.ones(n,1),'switched divergence',n)
  ix=test(T);ds=[d[i]for i in ix];T=T.extract(ix,ix);b=sum(1 for i,j in combinations(range(n),2) if T[i,j]<0)
  k=skew(n);dd=sp.Matrix(ds)
  check(sum(abs(x)for x in k*dd-sp.ones(n,1))<=4*b,'backward row estimate',n)
  s=0;dist=0
  for i,x in enumerate(ds,1):
   s+=x;dist+=abs(s-(-1 if i%2 else 0))
  pos=[i+1 for i,x in enumerate(ds)if x==1]
  check(R(dist,2)==sum(abs(a-2*j) for j,a in enumerate(pos,1)) and R(dist,2)<=b+n,'alternating transport',2)
  V=S/n;N=n*(n-1)//2;K=S+D
  G0=sp.eye(n)-d*d.T/(n*N)+(K*K.T-4*d*d.T/n)/(n*(n+2))
  E=-2*V*V.T+V*D-D*V
  rem=(4*V*V.T-2*(V*D-D*V)+sp.eye(n)-4*d*d.T/n)/(n*(n+2))-d*d.T/(n*N)
  check(G0==sp.eye(n)+V*V.T+E/n+rem,'metric expansion',n*n)
  alpha=(sp.eye(n)+V*V.T).inv()*d; beta=V.T*alpha
  check(dot(alpha,E*alpha)==-2*dot(beta,beta)+2*dot(beta,D*alpha),'first correction')
  tri=[(i,j,k)for i,j,k in combinations(range(n),3) if S[i,j]==S[j,k]==S[k,i]]
  if tri:
   i,j,k=rng.choice(tri)
   for a,b in ((i,j),(j,k),(k,i)):S[a,b]=-S[a,b];S[b,a]=-S[b,a]
# Symbolic odd polynomial in switching signs reduces to d_i and d_j on sign cube.
a,b,c,d=sp.symbols('a b c d');x,y=sp.symbols('x y')
u=y*a-x*b;w=x*c+y*d;P=sp.expand(u*(u+w)**2)
coefx=sp.expand((P.subs({x:1,y:1})+P.subs({x:1,y:-1}))/2)
coefy=sp.expand((P.subs({x:1,y:1})+P.subs({x:-1,y:1}))/2)
for i,j in [(-1,-1),(-1,1),(1,-1),(1,1)]:check(sp.expand(P.subs({x:i,y:j})-i*coefx-j*coefy)==0,'odd cubic reduction')
print('PASS',counts,'total',sum(counts.values()))
