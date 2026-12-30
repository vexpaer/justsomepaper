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
for m in range(160):
 A=unitary();u=A[0];v=A[1] if m%2==0 else unitary()[0]
 O=n2(ip(u,v));T=n2(ip(u,sigma([cj(a) for a in v],(2,2,2))))
 sr=[F(0)]*4;ss=sr[:];C=sr[:];sb=sr[:];sm=sr[:];sp=sr[:]
 ck(ip(u,u)==ip(v,v)==one)
 for op in ops:
  j=sum(k>0 for k in op)
  su=ip(u,sigma(u,op));sv=ip(v,sigma(v,op));suv=ip(v,sigma(u,op))
  ck(su[1]==sv[1]==0)
  sr[j]+=n2(su);ss[j]+=n2(sv);C[j]+=su[0]*sv[0];sb[j]+=n2(suv);sm[j]+=n2(sub(su,sv));sp[j]+=n2(add(su,sv))
 ck(sr[2]==ss[2]==3);ck(sr[1]+sr[3]==ss[1]+ss[3]==4)
 ck(C[2]==4*(O+T)-1);ck(C[3]==4*(O-T)-C[1]);ck(0<=O<=1 and T>=0)
 for j in range(4):ck(sb[j]==sum(K(j,l)*C[l] for l in range(4))/8)
 dif=-(100*(4+sm[1])-131*(sm[3]+sp[2])-514*sp[3])+400*sb[0]-524*sb[2]-2056*sb[3]
 ck(dif==-745*sm[1]-2980*(1-O)-4032*T);ck(dif<=0)
 if m%2==0:ck(O==0 and dif<=-2980)
r=F(1,41);q=(2980-14-9920*r)/16448
ck(q>0);ck(q*q-F(3,4)*r*q-r>0)
for k in range(10001):
 x=F(k,410000)
 ck(q*q-F(3,4)*x*q-x>0)
 ck(2980-9920*x-16448*q>=14)
# Verify the trace-cancellation Cauchy bound and spectral positive-part equation
for a in range(1,20):
 for b in range(0,a+1):
  c=a-b
  ck(a*a<=2*(b*b+c*c))
lo=F(74767439,10**8);hi=F(74767440,10**8)
ck(16*lo**4<5<16*hi**4)
A1lo=320*lo**3*(1-hi); A3hi=320*hi*(1-lo)**3;A4hi=80*(1-lo)**4
psi=100*A1lo-131*A3hi-514*A4hi
U=F(1988779,745);V=F(758752,221)
ck(psi>U+F(9,196)*(V-U))
ck(psi>U+F(3,16)*(2700-U)+F(1,26)*(V-U))
print('exact assertions',checks,'Bell witness lower rational',psi)
# Full rank-five principal-angle rounding identities, using direct 4-qubit Pauli traces.
def sigman(v,op):
 o=[zero]*len(v)
 for x,val in enumerate(v):
  y=x;phase=one
  for k,p in enumerate(op):
   bit=(x>>k)&1
   if p==1:y^=1<<k
   if p==2:y^=1<<k;phase=mul(phase,(F(0),F(1-2*bit)))
   if p==3:phase=scale(phase,1-2*bit)
  o[y]=mul(phase,val)
 return o
def psi_of(vecs):
 val=F(0)
 for op in product(range(4),repeat=4):
  j=sum(p>0 for p in op)
  if j in (1,3,4):
   a=sumg(ip(v,sigman(v,op)) for v in vecs)
   ck(a[1]==0)
   val+={1:100,3:-131,4:-514}[j]*n2(a)
 return val
def site0(u):return u+[zero]*8
def site1(v):return [zero]*8+v
for k in range(12):
 A=unitary(); U=A if k%2==0 else unitary()
 u=A[0];v=U[1]
 # Other full vectors separately orthogonal to u and v; 2+2.
 extra=[site0(A[2]),site0(A[3]),site1(U[4]),site1(U[5])]
 r,t=(F(3,5),F(4,5)) if k%3==0 else (F(5,13),F(12,13))
 w= [scale(x,r) for x in u]+[scale(x,t) for x in v]
 val=psi_of(extra+[w])
 p0=psi_of(extra+[site0(u)]);p1=psi_of(extra+[site1(v)])
 O=n2(ip(u,v));T=n2(ip(u,sigma([cj(a) for a in v],(2,2,2))))
 D=F(0)
 for op in ops:
  if sum(x>0 for x in op)==1:D+=n2(sub(ip(u,sigma(u,op)),ip(v,sigma(v,op))))
 ck(val==r*r*p0+t*t*p1+(r*t)**2*(-745*D-2980*(1-O)-4032*T))
 if k%2==0:ck(O==0 and val<=r*r*p0+t*t*p1-2980*(r*t)**2)
print('including full rank-five checks',checks)
