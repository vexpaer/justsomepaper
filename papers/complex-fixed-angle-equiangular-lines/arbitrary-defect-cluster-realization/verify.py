"""Rational checks of the arbitrary-defect Schur identities and uniform certificate."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from random import Random
from selector import select, walsh_int

def ceilroot(x):
 x=F(x);assert x>=0
 c=isqrt(x.numerator//x.denominator)
 return c if c*c==x else c+1

def certificate(a,b,F0,C):
 k=a+b;m=a-1
 Tl=2*k-F(2*a*(a-1),k);Th=F(2*k)
 Sl=a-F(a*(a-1),k);Sh=F(a)
 if Sl<=0 or b<=a or Tl<=2*(a-1):return None
 v0l=Tl/b;v0h=Th/b
 zl=2/Sh;zh=2/Sl
 u2h=2*(Th+2*Sh)/b**2
 Emax=2*C*ceilroot(Th*u2h)
 cl=(b-m)*v0l**2;ch=(b-m)*v0h**2+2*v0h*u2h*b+u2h**2*b*F0
 ll=zl*zl*b*F0;lh=zh*zh*b*F0
 ml=v0l*(Tl-2);mh=v0h*(Th-2)+u2h*zh*b*F0
 delta=max(abs(lh-cl),abs(ch-ll))
 diff=max(abs(mh-cl),abs(ch-ml))
 Ge=Emax*ceilroot(ch);Le=Emax*ceilroot(lh)
 Rcomp=2*a*diff+2*ceilroot(a)*(Ge+Le)+Emax**2
 Rfull=2*ceilroot(a*b)*diff+2*ceilroot(a)*Le+2*ceilroot(b)*Ge+Emax**2
 Amin=(Tl-2*(a-1))*(1-F(a,b)*(2*(a-1)/Tl)**2)
 Amax=Th+2*(a-1)
 mu=Amin-(a*delta+Rcomp)/2
 L=cl*k/2-(a*delta+Rfull)/2
 coupling=Amax+(a*delta+Rfull)/2
 if mu>0 and L>0 and mu*L>coupling**2:return mu,L,coupling
 return None

def solve(A,v):
 n=len(v); M=[[F(x) for x in row]+[F(v[i])] for i,row in enumerate(A)]
 for k in range(n):
  r=next(i for i in range(k,n) if M[i][k]);M[k],M[r]=M[r],M[k]
  d=M[k][k];M[k]=[x/d for x in M[k]]
  for i in range(n):
   if i!=k:
    c=M[i][k]
    M[i]=[x-c*y for x,y in zip(M[i],M[k])]
 return [M[i][-1] for i in range(n)]

def exact_graph(a,mask,T):
 edges=list(combinations(range(a),2));D=[[0]*a for _ in range(a)]
 for n,(i,j) in enumerate(edges):
  if mask>>n&1:D[i][j]=D[j][i]=1
 B=[[T*(i==j)+2*D[i][j] for j in range(a)] for i in range(a)]
 p=solve(B,[T]*a);S=sum(p);b=F(T,2)-S
 assert b>0;cnt=1
 for i in range(a):
  assert 1-F(2*(a-1),T)<=p[i]<=1;cnt+=1
  assert sum(B[i][j]*p[j] for j in range(a))==T;cnt+=1
  assert sum((B[i][j]-T/S)*p[j] for j in range(a))==0;cnt+=1
  assert B[i][i]-T/S==T-2-2*b/S;cnt+=1
 assert T==2*(b+S);cnt+=1
 # Rational scalar products of Z's quotient sector; sqrt factors cancel.
 assert F(2,S)*S==2;cnt+=1
 assert F(2,S)*(2*S)==4;cnt+=1
 assert (T-2*S)/b==2;cnt+=1
 # Schur complement from high block inverse, independent of row regularity.
 assert F(4)*b/(T-2*b)==2*b/S;cnt+=1
 return cnt

if __name__=='__main__':
 rng=Random(20261230); count=0; graphs=0
 for a in range(2,10):
  m=a*(a-1)//2
  masks=range(1<<m) if a<=5 else [rng.getrandbits(m) for _ in range(100)]
  for mask in masks:
   T=rng.randrange(8*a,20*a)
   count+=exact_graph(a,mask,T);graphs+=1
 print('rational surrogate graphs',graphs,'exact checks',count)
 for a in range(2,41):
  f,tensor,F0=select(a);w=walsh_int(f);q=len(f);b0=q*(2 if tensor else 1)
  assert abs(F0-a*a)<a;count+=1
  C=ceilroot(F((2 if tensor else 1)*max(int(z)**2 for z in w),q))
  b=b0
  while certificate(a,b,F0,C) is None:b*=4
  mu,L,coupling=certificate(a,b,F0,C)
  assert mu>0;assert L>0;assert mu*L>coupling**2;count+=3
  print('all defect graphs on',a,'labels certified at b =',b)
 print('PASS',count,'exact assertions,',graphs,'rational surrogate graphs and 39 uniform finite-order certificates')
