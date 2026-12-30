from fractions import Fraction as F
from itertools import product
from math import comb
import random
random.seed(2508)
zero=(F(0),F(0));one=(F(1),F(0))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cj(a):return a[0],-a[1]
def scale(a,b):return a[0]*b,a[1]*b
def n2(a):return a[0]**2+a[1]**2
def ip(u,v):return sumg(mul(cj(a),b) for a,b in zip(u,v))
def sumg(xs):
 r=zero
 for x in xs:r=add(r,x)
 return r
def unitary():
 U=[[one if i==j else zero for i in range(8)] for j in range(8)]
 for _ in range(9):
  i,j=random.sample(range(8),2);a,b=random.choice([(F(3,5),(F(4,5),F(0))),(F(5,13),(F(12,13),F(0))),(F(4,5),(F(0),F(3,5)))])
  u,v=U[i],U[j]
  U[i]=[add(scale(x,a),neg(mul(cj(b),y))) for x,y in zip(u,v)]
  U[j]=[add(mul(b,x),scale(y,a)) for x,y in zip(u,v)]
 return U
ops=list(product(range(4),repeat=3))
def sigma(v,op):
 o=[zero]*8
 for x,val in enumerate(v):
  y=x;phase=one
  for k,p in enumerate(op):
   bit=(x>>k)&1
   if p==1:y^=1<<k
   if p==2:y^=1<<k;phase=mul(phase,(F(0),F(1-2*bit)))
   if p==3:phase=scale(phase,1-2*bit)
  o[y]=mul(phase,val)
 return o
def K(j,l):
 return sum((-1)**i*3**(j-i)*(comb(l,i) if i<=l else 0)*(comb(3-l,j-i) if j-i<=3-l else 0) for i in range(j+1))
checks=0
def ck(p):
 global checks
 assert p
 checks+=1

# Exact pure-pair transition calculations and weighted Hilbert-Schmidt row bounds.
random.seed(3082)
L=16448; M=4192; K0=M*(L-M)
def spin(v): return sigma([cj(x) for x in v],(2,2,2))
def sectors(u,v):
 return [ip(v,sigma(u,p)) for p in ops]
def cross(a,b,j):
 return sumg(mul(cj(x),y) for x,y,p in zip(a,b,ops) if sum(t>0 for t in p)==j)
def lens(a): return [cross(a,a,j)[0] for j in range(4)]
def wcross(a,b): return add(scale(cross(a,b,2),524),scale(cross(a,b,3),2056))
def fcross(a,b): return sub(scale(cross(a,b,0),400),wcross(a,b))
def lincombo(arr,c):
 return [sumg(scale(row[k],t) for row,t in zip(arr,c)) for k in range(len(arr[0]))]
def signed(Ls):
 s=lens(Ls);return 400*s[0]-524*s[2]-2056*s[3]
for k in range(120):
 U=unitary(); V=unitary() if k%3==0 else (U[1:]+U[:1] if k%3==1 else [spin(u) for u in U])
 r=2+k%4
 A=[sectors(u,v) for u,v in zip(U[:r],V[:r])]
 for i in range(r):
  u,v=U[i],V[i];o=n2(ip(u,v));tau=n2(ip(u,spin(v)));s=lens(A[i]);ck(o+tau<=1)
  ck(s[0]==o);ck(sum(s)==8);ck(s[2]==4*(1-tau)-o)
  ck(0<=s[1]<=2+o+tau<=3)
  # Swap sign probabilities recover all four sectors; P2 >=0.
  p3=tau/8;p1=(1-o)/2-p3;p2=(2+o+tau-s[1])/8;p0=1-p1-p2-p3
  ck(min(p0,p1,p2,p3)>=0);ck(s[1]==3*p0+p1-5*p2+9*p3)
  wii=wcross(A[i],A[i])[0];var=8*(524**2*s[2]+2056**2*s[3])-wii*wii
  ck(var>=0);ck(var<=F(L*L,4)-K0*s[2]/8)
  ck(sum(n2(wcross(A[i],A[j])) for j in range(r) if j!=i)<=var)
  for j in range(r):
   if j==i:continue
   ck(ip(U[i],U[j])==ip(V[i],V[j])==zero)
   t0,t1,t2,t3=[cross(A[i],A[j],l) for l in range(4)]
   ck(sumg([t0,t1,t2,t3])==zero)
   # Cross Pauli parity coefficient <Bi,tilde Bj>.
   sij=mul(ip(U[i],spin(V[j])),ip(spin(U[j]),V[i]))
   ck(sumg([t0,neg(t1),t2,neg(t3)])==scale(sij,8))
   ck(fcross(A[i],A[j])==sumg([scale(t0,924),scale(t1,2056),scale(sij,6128)]))
   tauj=n2(ip(U[j],spin(V[j])))
   ck(n2(sij)<=(1-tau)*(1-tauj))
   ck(n2(t1)<=9)
 # Arbitrary rational singular coefficients, check exact spinflip high-overlap bound on full rounding deficit.
 c=[F(random.randint(1,30),60) for i in range(r)]
 b=[x*x for x in c];B=sum(b);T=sum(x*n2(ip(u,spin(v))) for x,u,v in zip(b,U,V))
 O=sum(x*n2(ip(u,v)) for x,u,v in zip(b,U,V))
 if r==2:
  dif=F(0)
  for i in range(r):
   u,v=U[i],V[i];o=n2(ip(u,v));tau=n2(ip(u,spin(v)))
   d=sum(n2(sub(ip(u,sigma(u,p)),ip(v,sigma(v,p)))) for p in ops if sum(x>0 for x in p)==1)
   dif+=b[i]*(-745*d-2980*(1-o)-4032*tau)
  dif+=signed(lincombo(A,c))-sum(b[i]*signed(A[i]) for i in range(r))
  ck(dif<=13220*B-14064*T)
  if lincombo(A,c)[0]==zero:ck(dif<=11372*B-12216*T)
# Sharp pure-pair transition example, exact by product state.
e=[one]+[zero]*7
ck(lens(sectors(e,e))[1]==3)
# Rational verification of thresholds; monotonic bracket and concavity argument in paper.
for r,k in [(2,21),(3,28),(4,31),(5,33)]:
 C=F(-2980+2580*r)+F(L*(r-2),r-1)
 ck(C>0)
 for i in range(3001):
  x=F(i,3000*k)
  V0=F(L*L,4)-K0*(F(1,2)-F(r-1,8)*x)
  ck(V0>=36_000_000)
  ck(x*K0*K0<4*4032**2*V0)
  d=2980-29-C*x
  ck(d>0 and d*d>4*x*V0)
 ck(13220-F(19,20)*14064 < -140)
 ck(11372-F(15,16)*12216 < -80)
print("exact assertions",checks)
