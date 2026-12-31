"""Exact outward rational simplex-cover certificates for the nonattainment splits."""
from fractions import Fraction as F
from math import isqrt,comb
from pprint import pprint
b=F(9,8);c=F(87,20);p=1+b;K=4*c*p/(p+c);a=(c-p)/(c+p);M=37-3*b-K;cap=F(11149,400);eps=M-cap
C1=8*p-4*(b*b-1);C2=8*p-2*K-8*(b*b-1)
S=1<<16; D=10**12
assert C1>0 and C2>0 and eps>0
def low_sqrt(q):
 assert q>=0
 return F(isqrt(q.numerator*D*D//q.denominator),D)
def high_sqrt(q):return low_sqrt(q)+F(1,D)
R2=high_sqrt(F(2))
def cover(r):
 stack=[(0,S,0,S,0,S)];nodes=leaves=0;margin=F(100);maxdepth=0
 while stack:
  nodes+=1
  assert nodes<=2_000_000
  x,X,y,Y,z,Z=[F(i,S) for i in stack.pop()]
  z2=eps*X/(C1 if r==1 else C2)
  d=eps*(1-x)*Y/K
  q0=high_sqrt(eps*(1-x)*(1-y)*Z/(p+c))
  cross=eps*(1-x)*(1-y)*(1-z)
  h=(b-1)*high_sqrt(r*z2)
  t=(h+high_sqrt(cross/4+r*(b*b-1)**2*z2*z2/4))/2
  if r==1:
   q=q0+a*high_sqrt(8*d)
   rho=t+high_sqrt(d)
   e=high_sqrt(2*z2+q*q/8)
   L=8*(rho+e)**2+e*e
   # L<1/2 ensures nearest rounding has size4 and D<=1-sqrt(1-2L).
   m=a-q-1+low_sqrt(1-2*L) if L<F(1,2) else -1
  else:
   e1=6*z2+d;g=2-2*high_sqrt(e1)
   if g<=0:m=-1
   else:
    s0=e1/(2*g); L=(t+high_sqrt(s0))**2
    err=q0+2*L+2*a*s0;lo=(a-err)/2;hi=(a+err)/2
    if 0<lo<=hi<F(1,2) and L<1:
     C=(1+R2)*L+2*high_sqrt(L)+a*((1+R2)*s0+2*high_sqrt(s0))
     m=2*low_sqrt(lo*(1-lo))-C-q0
    else:m=-1
  if m>0:
   leaves+=1;margin=min(margin,m);continue
  box=tuple(int(i*S) for i in (x,X,y,Y,z,Z))
  widths=[box[i+1]-box[i] for i in range(0,6,2)]
  assert max(widths)>1,(r,box,m)
  i=2*widths.index(max(widths));mid=(box[i]+box[i+1])//2
  stack.extend((box[:i]+(mid,)+box[i+1:],box[:i+1]+(mid,)+box[i+2:]))
  maxdepth=max(maxdepth,len(stack))
 assert nodes+1==2*leaves and margin>(F(679,10**6) if r==1 else F(3761,10**6))
 print('PASS',r,'nodes',nodes,'leaves',leaves,'min margin >',float(margin),'stack',maxdepth)
cover(1);cover(2)
# Bell transfer exact, with new bound cap
lam=F(1612,10**6);eta=F(819,10**6)
w=[1+lam*(v-cap/80)+eta*(F(i==0)-F(5,16))for i,v in enumerate((0,1,0,-b,-c))]
lo=F(7476743906,10**10);hi=F(7476743907,10**10)
assert lo**4<F(5,16)<hi**4 and min(w)>0
B=[F(16,5)-1/w[0]]+[-1/q for q in w[1:]]
assert all(B[i]>B[i+1] for i in range(4))
for delta,lb in [(F(0),F(106,100000)),(F(1,10**7),F(752,10**6)),(F(2,10**7),F(444,10**6)),(F(3,10**7),F(136,10**6)),(F(344,10**9),F(122,10**8))]:
 f=lo-delta;val=5*min(w)*sum(B[i]*comb(4,i)*f**(4-i)*(1-f)**i for i in range(5))/(lam*(1+c))
 assert val>lb
 print('sigma',float(delta),float(val))
# Remaining cases of the geometry, including both small-polarization cases.
assert max(F(36)-9*b,F(36)-4*b-c,F(32)-c,F(18),2+2*F(6,5)**2+16*R2,F(26)+2*F(4,5)**2,F(160867,5800))<cap
assert F(39)-b-8-(c-2)==F(1101,40) # 27.525
assert max(F(259,10)-F(1,40)+2*s*s+2*t*t-16*t+12*s*t-F(7,20)*(s-t)**2 for s in [0,1] for t in [0,2])==F(1101,40)
