"""Exact rational checks of sector identities and signed one-classical-site bounds."""
from fractions import Fraction as F
from itertools import combinations, product
import random, math
import numpy as np

rng=random.Random(1918)
checks=0
def ck(x,n=1):
 global checks
 assert x
 checks+=n

# Matrix numerators are real and imaginary Gaussian-integer parts.
def unitary_projector(n,r):
 D=1<<n
 R=np.eye(D,dtype=object); I=np.zeros((D,D),dtype=object); q=1
 for _ in range(12):
  i,j=rng.sample(range(D),2)
  a,b,c=rng.choice([(3,4,5),(5,12,13),(8,15,17),(0,1,1),(1,0,1)])
  a*=rng.choice([-1,1]);b*=rng.choice([-1,1]); z=rng.randrange(4)
  ri,rj,ii,ij=[x.copy() for x in (R[i],R[j],I[i],I[j])]
  def phase(x,y,s):
   return [(x,y),(-y,x),(-x,-y),(y,-x)][s%4]
  rj1,ij1=phase(rj,ij,z);ri1,ii1=phase(ri,ii,-z)
  R*=c;I*=c
  R[i]=a*ri+b*rj1;I[i]=a*ii+b*ij1
  R[j]=-b*ri1+a*rj;I[j]=-b*ii1+a*ij
  q*=c
 ck(np.array_equal(R.T@R+I.T@I,q*q*np.eye(D,dtype=object)),D*D)
 ck(np.array_equal(R.T@I-I.T@R,np.zeros((D,D),dtype=object)),D*D)
 ix=rng.sample(range(D),r);R=R[:,ix];I=I[:,ix]
 P=(R@R.T+I@I.T,I@R.T-R@I.T,q*q)
 return P

def traceprod(P,Q):
 R,I,d=P;S,J,e=Q
 return F(sum((R*S+I*J).flat),d*e)

def spin(P):
 R,I,d=P;D=len(R);ix=list(reversed(range(D)));s=np.array([(-1)**i.bit_count() for i in range(D)],dtype=object)
 return R[np.ix_(ix,ix)]*np.outer(s,s),-I[np.ix_(ix,ix)]*np.outer(s,s),d

def add(P,Q,s=1):
 R,I,d=P;S,J,e=Q
 if d==e:return R+s*S,I+s*J,d
 return R*e+s*S*d,I*e+s*J*d,d*e

def coeffs(P,n):
 R,I,d=P;D=1<<n;cs=[[] for _ in range(n+1)]
 for w in product(range(4),repeat=n):
  m=sum((a in (1,2))<<k for k,a in enumerate(w))
  z=sum((a in (2,3))<<k for k,a in enumerate(w))
  p=w.count(2)%4
  x=y=0
  for i in range(D):
   sign=(-1)**((i&z).bit_count())
   x+=sign*R[i,i^m];y+=sign*I[i,i^m]
  x,y=[(x,y),(-y,x),(-x,-y),(y,-x)][p]
  ck(y==0);cs[n-w.count(0)].append(F(x,d))
 return cs
def sector(cs):return [sum(x*x for x in v) for v in cs]
def cross(A,B):return [sum(x*y for x,y in zip(a,b)) for a,b in zip(A,B)]
def block(P,Q):
 R,I,d=P;S,J,e=Q
 D=len(R);Z=np.zeros((D,D),dtype=object)
 return np.block([[R*e,Z],[Z,S*d]]),np.block([[I*e,Z],[Z,J*d]]),d*e

def sqrootbound(z,v):
 # z <= sqrt(v), all exact
 ck(v>=0)
 return z<=0 or z*z<=v

K=F(18832,151);den=F(352)-F(8,11)-2*K
ck(K==151-F(126**2,4*151));ck(den==F(169160,1661))
bounds=[F(517),668-K+F(8,11),668-K+F(256)/den]
ck(max(bounds)<546)
l=F(74767439,10**8);u=F(74767440,10**8)
ck((2*l)**4<5<(2*u)**4)
lo=20*320*l**3*(1-u)-24*320*u*(1-l)**3-107*80*(1-l)**4
ck(lo>548)
ck(F(548-546,720-546)==F(1,87))
ck(F(2,16*127)==F(1,1016));ck(F(2,16*107)==F(1,856))
# Direct unweighted cube centroid maximum, independently recomputed.
max1=0
for S in combinations(range(16),5):
 b=sum(sum((-1)**((s>>k)&1) for s in S)**2 for k in range(4))
 ck(b<=36);max1=max(max1,b)
ck(max1==36)

def check_pair(n,r,s):
 D=1<<n;P=unitary_projector(n,r);Q=unitary_projector(n,s)
 cp,cq=coeffs(P,n),coeffs(Q,n);a,b=sector(cp),sector(cq);x=cross(cp,cq)
 ck(a[0]==r*r and sum(a)==D*r);ck(b[0]==s*s and sum(b)==D*s)
 ck(sum(x)==D*traceprod(P,Q));ck(sum(x[1:])<=D*min(r,s)-r*s)
 YP,YQ=add(P,spin(P)),add(Q,spin(Q));XP,XQ=add(P,spin(P),-1),add(Q,spin(Q),-1)
 E=sum(x[2::2]);O=sum(x[1::2])
 ck(E==F(D,4)*traceprod(YP,YQ)-r*s)
 ck(O==F(D,4)*traceprod(XP,XQ))
 ck(sum(a[1::2])==F(D,2)*(r-traceprod(P,spin(P))))
 ck(sum(b[1::2])==F(D,2)*(s-traceprod(Q,spin(Q))))
 # Complement negative nonidentity coefficients, and Y -> 2I-Y.
 R,I,d=P;C=(d*np.eye(D,dtype=object)-R,-I,d)
 cc=coeffs(C,n)
 ck(all(cc[j][k]==-cp[j][k] for j in range(1,n+1) for k in range(len(cp[j]))),4**n-1)
 if n!=3 or r+s!=5 or r>s:return
 ap,bp,cp3=a[1:];aq,bq,cq3=b[1:];op=ap+cp3;oq=aq+cq3
 gh=8*r-r*r+8*s-s*s
 if r==0: t2=(oq-4)/8;ck(0<=t2<=1);ck(sqrootbound((1+4*t2-cq3)/4,t2))
 if r==1:
  ck(op==4 and cp3>=1);u2=(16-oq)/8;ck(0<=u2<=2)
  ck(sqrootbound(x[2]/4,u2));ck(sqrootbound(-x[2]/4,u2))
 if r==2:
  z2=(8-op)/8;u2=(12-oq)/8;t2=1-u2
  ck(0<=z2<=1 and 0<=u2<=1)
  ck(sqrootbound((1+4*t2-cq3)/4,t2))
  if x[2]>2:
   ck(u2>0);ck(sqrootbound(((x[2]-2)**2/(16*u2)-1-z2)/2,z2))
  # Exact lower interval endpoint as well.
  if x[2]<-2:
   # Exact lower interval via twice isolating a nonnegative radical.
   w=(-x[2]-2)/4
   if not (sqrootbound(w,z2) or sqrootbound(w,u2)):
    A=w*w+u2-z2*(1+u2)
    ck(w>z2);ck(A<=0 or A*A<=4*(w-z2)**2*u2)
 four=sector(coeffs(block(P,Q),4));psi=20*four[1]-24*four[3]-107*four[4]
 ck(psi==20*(r-s)**2-24*gh+44*(op+oq)-151*(cp3+cq3)+40*x[1]+48*x[2]+166*x[3])
 ck(psi<=bounds[r]<546)

for r,s in [(0,5),(1,4),(2,3)]:
 for _ in range(100):check_pair(3,r,s)
for n in (2,3,4):
 for _ in range(50):check_pair(n,rng.randrange(1<<n),rng.randrange(1<<n))
print(f"PASS: {checks:,} exact rational/Gaussian-integer assertions/entries, 450 random projector pairs")
print("rational upper bounds:",*[str(z) for z in bounds])
print("Bell target certified lower:",float(lo),"coherence thresholds",F(1,1016),F(1,856))

# Independent canonical spectral example: matched sorted principal angles simultaneously
# attain both cross extrema. The even trace is sum of (1+rho)(1+rho')+(1-rho)(1-rho'),
# the odd trace is sum of 2sin sin'. Exact rational Pythagorean lists and permutations.
def angle():
 t=F(rng.randrange(0,20),20)
 return (1-t*t)/(1+t*t),2*t/(1+t*t)
old=checks
for rank in (1,2,3,4,5,6):
 for _ in range(150):
  p=sorted([angle() for i in range(rank)],reverse=True)
  q=sorted([angle() for i in range(rank)],reverse=True)
  matchE=sum(2+2*a*c for (a,b),(c,d) in zip(p,q));matchO=sum(2*b*d for (a,b),(c,d) in zip(p,q))
  for t in range(12):
   v=q.copy();rng.shuffle(v)
   e=sum(2+2*a*c for (a,b),(c,d) in zip(p,v));o=sum(2*b*d for (a,b),(c,d) in zip(p,v))
   ck(e<=matchE and o<=matchO)
  # Explicit 2x2 normalized P=(Y+X)/2 idempotence from Pythagorean identity
  for a,b in p+q:
   ck(a*a+b*b==1);ck((1+a)**2+b*b==2*(1+a));ck((1-a)**2+b*b==2*(1-a))
print(f"PASS: {checks-old:,} additional exact canonical simultaneous-alignment checks; total {checks:,}")
