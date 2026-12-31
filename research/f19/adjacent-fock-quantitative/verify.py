#!/usr/bin/env python3
"""Exact directed integer certificate of quantitative F19 on adjacent Fock spans.
For each m in the command-line list, prove A-1 <= 3/4(H²-1) on span(|m>,|m+1>).
No floating point, no use of removable assertions."""
from fractions import Fraction as Q
from math import isqrt, factorial, comb
from bisect import bisect_right
import sys
F=2**80
NV=512
NR=256
NT=40*NR
NA=256
def req(a,msg):
 if not a:raise ArithmeticError(msg)
def ce(n,d): return -((-n)//d)
def qlo(q):return q.numerator*F//q.denominator
def qhi(q):return ce(q.numerator*F,q.denominator)
def ml(a,b):return a*b//F
def mh(a,b):return ce(a*b,F)
def sl(a):return isqrt(a*F)
def sh(a):
 x=isqrt(a*F);return x+(x*x!=a*F)
def arctan(z,n):return sum((-1)**k*z**(2*k+1)/Q(2*k+1) for k in range(n+1))
pi_low=16*arctan(Q(1,5),31)-4*arctan(Q(1,239),30)
pi_high=16*arctan(Q(1,5),30)-4*arctan(Q(1,239),31)
req(3<pi_low<pi_high<4,'pi')
cos=[]
for k in range(NA):
 z=Q(qlo(pi_low*k/(2*NA)),F)
 cos.append(min(F,qhi(sum((-1)**j*z**(2*j)/factorial(2*j) for j in range(13)))))
req(all(cos[i]>=cos[i+1]>=0 for i in range(NA-1)), 'cos')
cs=[0]
for c in cos:cs.append(cs[-1]+c)
negcos=[-c for c in cos]
def ang(a,b):
 if b==0:return a
 K=bisect_right(negcos,-ce(a*F,b))
 return ce(ce(b*cs[K],F)+(NA-K)*a,NA)
h=Q(1,NR)
def es(n):return sum((-h)**j/factorial(j) for j in range(n+1))
el,eu=qlo(es(13)),qhi(es(12))
lo=hi=F;wl=[];wu=[]
for j in range(NT):
 nlo=ml(lo,el);nhi=mh(hi,eu);wl.append(ml(lo,F-eu));wu.append(mh(hi,F-el));lo,hi=nlo,nhi
exp_tail=hi
def lag(n,alpha):
 return [Q((-2)**k*comb(n+alpha,n-k),factorial(k)) for k in range(n+1)]
def polys(P,j):
 # shifted polynomial P((j+x)/NR), 0<=x<=1.
 n=len(P)-1; fac=factorial(n); den=fac*NR**n
 C=[int(p*fac)*NR**(n-k) for k,p in enumerate(P)]
 vals=[sum(C[l]*comb(l,k)*j**(l-k) for l in range(k,n+1)) for k in range(n+1)]
 return ((vals[0]+sum(min(0,z) for z in vals[1:]))*F//den,ce((vals[0]+sum(max(0,z) for z in vals[1:]))*F,den))
def tail_poly(P):
 # integral of |polynomial| e^-t from 40 up; absolute coefficient expansion
 ans=Q(0);T=40
 for k,c in enumerate(P):
  ans+=abs(c)*sum(Q(factorial(k),factorial(j))*T**j for j in range(k+1))
 return mh(exp_tail,qhi(ans))
def check(m):
 p=[(-1)**m*x for x in lag(m,0)];q=[(-1)**(m+1)*x for x in lag(m+1,0)];r=lag(m,1)
 tail=tail_poly(p)+tail_poly(q)+tail_poly([Q(0)]+r)
 R=[]
 for j in range(NT):
  a=polys(p,j);b=polys(q,j);c=polys(r,j)
  cross=mh(sh(qhi(Q(2*(j+1),NR*(m+1)))),max(abs(c[0]),abs(c[1])))
  u=Q(2*j,NR)
  x=sl(qlo(u**m/factorial(m)));y=sl(qlo(u**(m+1)/factorial(m+1)))
  R.append((a[0],a[1],b[0],b[1],cross,x,y))
 worst=F*100
 for i in range(NV):
  al=sl(i*F//NV);bl=sl((NV-i-1)*F//NV)
  vmax=max(i*(NV-i),(i+1)*(NV-i-1))
  if 2*i<=NV<=2*(i+1):vmax=max(vmax,NV*NV//4)
  ab=sh(ce(vmax*F,NV*NV))
  H=0;W=tail
  for j,(p0,p1,q0,q1,cross,x,y) in enumerate(R):
   aa=ml(al,x);bb=ml(bl,y);M=max(aa,bb);n=min(aa,bb)
   if M:
    n2=n*n;M2=M*M
    lower=M+n2//(4*M)+n2*n2//(64*M*M2)+n2**3//(256*M*M2*M2)+25*n2**4//(16384*M*M2**3)
   else:lower=0
   H+=ml(wl[j],lower)
   a0=min(i*p0+(NV-i)*q0,(i+1)*p0+(NV-i-1)*q0)
   a1=max(i*p1+(NV-i)*q1,(i+1)*p1+(NV-i-1)*q1)
   A=ce(max(abs(a0),abs(a1)),NV)
   B=mh(2*ab,cross)
   W+=mh(wu[j],ang(A,B))
  # 3(H²-1) - 4(A-1) = 3H² -4A +1
  margin=3*ml(H,H)-4*W+F
  req(margin>0,(m,i,margin))
  worst=min(worst,margin)
 print(m, NV*NT, 'cells', 'min 4x gap',worst,'/',F,flush=True)
for m in map(int,sys.argv[1:] or ['3','4','5','6','7','8']):check(m)
