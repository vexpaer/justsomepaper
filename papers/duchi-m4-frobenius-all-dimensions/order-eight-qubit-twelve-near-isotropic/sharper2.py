from fractions import Fraction as F
from math import comb
from reduce_full import calc,forest_bound
A=calc();N=12
# Input delta=uniform spectral operator cap; D2<=3 delta^2/2 by covariance cutoff.
def contribution(k,w,delta):
 n,E=k;es=[(a,b,t)for a,b,t in E if t];cs=[(a,b)for a,b,t in E if not t];h=delta/4
 D2=F(3,2)*delta**2;Fcov=48+D2
 # bound absolute trace Delta^r for r>=2
 def tracepow(r):return D2*delta**(r-2)
 # trace E_p = tr Delta^p + tr Delta^(p+1)/4
 def trE(p):
  if p==1:return F(0),D2/4
  u=tracepow(p)+tracepow(p+1)/4
  return (F(0) if p%2==0 else -u),u
 # default bound
 pows=[t for a,b,t in es];u=forest_bound(k,h)*delta**sum(pows)/4**len(pows)
 lo,hi=-u,u
 if n==1:
  # only E loops
  _,_,p=es[0]
  if len(es)==1:lo,hi=trE(p)
  elif len(es)==2 and es[0][2]==es[1][2]:lo=F(0)
  elif all(t%2==0 for t in pows):lo=F(0)
 if n==2 and len(es)==1 and es[0][0]!=es[0][1] and cs:
  # Hadamard C^m paired with E_p: use binomial Gram expansion, subtract trace E_p.
  m=len(cs);p=es[0][2]
  # l=0 vanishes; l=1 term tr(Delta^p M^2). For p=1 nonnegative, upper 8D2+delta D2.
  # p>=2 bounds from absolute Δ^p trace and M<=4+delta.
  if p==1:l1lo=F(0);l1hi=(8+delta)*D2
  else:l1hi=(4+delta)**2*tracepow(p);l1lo=F(0) if p%2==0 else -l1hi
  # l>=2: trace B_l<=Fcov, PSD; Δ^p norm<=delta^p
  zhi=(2**m-1-m)*delta**p*Fcov;zlo=F(0)if p%2==0 else -zhi
  tlo,thi=trE(p)
  lo=max(lo,F(m*l1lo+zlo,1)/(4*2**m)-thi);hi=min(hi,F(m*l1hi+zhi,1)/(4*2**m)-tlo)
 if n==2 and len(es)==1 and es[0][0]==es[0][1] and cs:
  p=es[0][2];m=len(cs);a,b=trE(p)
  # row sum C^m in [rlo,rhi], using weighted Jensen for m>=2
  if m==1:rlo=rhi=F(5)
  else:rlo=(3-h)**(m-1)/5**(m-2);rhi=3+h
  mid=(rlo+rhi)/2;err=12*delta**p/4*(rhi-rlo)/2
  lo=max(lo,mid*a-err);hi=min(hi,mid*b+err)
 if n==2 and len(es)==2 and not cs and all(a!=b for a,b,t in es):
  p=sum(pows);u2=(4+delta)**2*tracepow(p)/16
  lo=max(lo,F(0) if p%2==0 else -u2);hi=min(hi,u2)
 assert lo<=hi
 return w*(hi if w>0 else lo)
def ordinary(delta):
 h=delta/4;r=3+h;D2=F(3,2)*delta**2
 T=120+F(3,4)*D2+F(1,8)*delta*D2;tri=min(T,12*r*r)
 four=1*12*r*r*5+11*12*r*r*5+5*12*r**3+3*12*r*r*5+11*min(12*r*25,(5**4+8+3*(1+delta/2)**4))
 return 83940-838*F(108,5)+F(16000,2187)*12*r*r+212*T+four
def bound(delta):
 o=ordinary(delta);e=sum(contribution(k,w,delta)for k,w in A.items()if any(t for a,b,t in k[1]));return o,e,o+e
if __name__=='__main__':
 for d in [F(0),F(1,3),F(1,2),F(2,3),F(3,4),F(1),F(3,2),F(2)]:
  print(d,*[round(float(v),3)for v in bound(d)])
