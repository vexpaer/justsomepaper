"""Exact conservative finite b certification for every d-regular graph on a labels.
The bound follows the two compressed matrices' elementary Schur estimates."""
from fractions import Fraction as F
from math import isqrt
from verify import select,walsh_int

def ceilroot(x):
 x=F(x);assert x>=0
 c=isqrt(x.numerator//x.denominator)
 return c if c*c==x else c+1

def certificate(a,d,b,F0,C):
 k=a+b;m=a-1
 tl=2*(k-1)-F(2*a*d,k);th=F(2*(k-1))
 xl=tl-2*a+2+2*d;xh=th-2*a+2+2*d
 yl=tl-2*b+2;yh=th-2*b+2
 if xl<=0 or yl<=0 or b<=a:return None
 v0l=(tl+2)/b;v0h=(th+2)/b
 zl=xl/(a*b);zh=xh/(a*b)
 u2h=2*(th+2+yh)/b**2
 Emax=2*C*ceilroot((th+2)*u2h)
 cl=(b-m)*v0l**2;ch=(b-m)*v0h**2+2*v0h*u2h*b+u2h**2*b*F0
 ll=zl*zl*b*F0;lh=zh*zh*b*F0
 ml=v0l*tl;mh=v0h*th+u2h*zh*b*F0
 delta=max(abs(lh-cl),abs(ch-ll))
 diff=max(abs(mh-cl),abs(ch-ml))
 Ge=Emax*ceilroot(ch);Le=Emax*ceilroot(lh)
 Rcomp=2*a*diff+2*ceilroot(a)*(Ge+Le)+Emax**2
 Rfull=2*ceilroot(a*b)*diff+2*ceilroot(a)*Le+2*ceilroot(b)*Ge+Emax**2
 Amin=min(tl+2-2*d,tl+2,xl+yl)*(1-F(a,b)*(1-F(2*b,xh))**2)
 Amax=max(th+2+2*d,th+2,xh+yh)
 mu=Amin-(a*delta+Rcomp)/2
 L=cl*k/2-(a*delta+Rfull)/2
 coupling=Amax+(a*delta+Rfull)/2
 if mu>0 and L>0 and mu*L>coupling**2:return mu,L,coupling
 return None
if __name__=='__main__':
 checks=0
 for a in range(2,41):
  f,tensor,F0=select(a);w=walsh_int(f);q=len(f);b0=q*(2 if tensor else 1)
  C=ceilroot(F((2 if tensor else 1)*max(int(z)**2 for z in w),q))
  # Every 1<=d<a, including unrealizable degree patterns, is covered as an inequality.
  worst=0
  for d in range(1,a):
   b=b0
   while b<=a*d or not certificate(a,d,b,F0,C):b*=4
   mu,L,coupling=certificate(a,d,b,F0,C)
   assert mu>0 and L>0 and mu*L>coupling**2
   assert b>=b0 and b> a*d
   checks+=4;worst=max(worst,b)
  print(a,'all d certificate individual b <=',worst)
 print('PASS',checks,'exact rational inequalities across 780 (a,d) cases')
