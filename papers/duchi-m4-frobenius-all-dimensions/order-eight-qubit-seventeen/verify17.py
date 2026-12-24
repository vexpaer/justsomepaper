#!/usr/bin/env python3
"""Exact rational qubit event bound primitives for the length-seventeen certificate."""
from base_verify import *
from math import isqrt
import json
from functools import lru_cache
data=[list(map(int,l.split())) for l in Path('certs.txt').read_text().splitlines()]
S,nr,no,nt=data[0]; options=[tuple(z) for z in data[1:1+no]]; triples=[tuple(z) for z in data[1+no:1+no+nt]]
assert all((i,j) in pairs and (t,l,g) in choices(i,j) for i,j,t,l,g in options)
assert len(set(triples))==350 and all(len(set(e))==3 and any(all(i in E for i in e) for E in valid) for e in triples)
descs=[desc(e) for e in triples]
# Additional exact spectral coupling upper bounds for diagonal event pairs.
from itertools import combinations
def geom0(i,j):
 a,b=events[i];x,y=events[j];s=sorted({a,b,x,y})
 if len(s)==3:return s[1]-s[0],s[2]-s[1],False
 A,B,E,J=s
 if b<x or y<a:return B-A,J-E,False
 if (a,b)==(A,J) or (x,y)==(A,J):return B-A+J-E,E-B,False
 return J-A,0,True
for i,j in pairs:
 l,g,cross=geom0(i,j)
 if not cross and ((l%2==0 and g%2==0) or l==g):
  options.append((i,j,3,l,g))
for i,j in pairs:
 l,g,cross=geom0(i,j)
 if cross:
  for b in range(5,10):options.append((i,j,b,0,0))
for i,j in pairs:options.append((i,j,10,0,0))
for i,j in pairs:
 l,g,cross=geom0(i,j)
 if cross:
  for t in range(11,22):options.append((i,j,t,0,0))
no=len(options)
def eventgen(E):
 groups=[{i}for i in range(8)];gen=[]
 for j in sorted(E):
  u,v=events[j];i=next(i for i,g in enumerate(groups)if u in g);k=next(i for i,g in enumerate(groups)if v in g)
  if i!=k:groups[i]|=groups[k];groups.pop(k);gen.append(j)
 lab=[next(j for j,g in enumerate(groups)if i in g)for i in range(8)]
 a=[[0]*len(groups)for _ in groups]
 for i,j in zip(lab,lab[1:]):a[i][j]+=1;a[j][i]+=1
 return tuple(gen),tuple(tuple(row)for row in a)
def peel(a):
 e=[]
 a=[list(row)for row in a]
 while len(a)>1:
  deg=[sum(x>0 for x in row)for row in a]
  if min(deg)!=1:break
  i=deg.index(1);e.append(sum(a[i]))
  a=[[x for j,x in enumerate(row)if j!=i]for k,row in enumerate(a)if k!=i]
 return tuple(e),tuple(tuple(row)for row in a)
def cycles(a):
 from itertools import permutations
 v=len(a);out=set()
 for l in range(3,v+1):
  for seq in combinations(range(v),l):
   k=seq[0]
   for p in permutations(seq[1:]):
    t=(k,)+p
    if all(a[i][j] for i,j in zip(t,t[1:]+t[:1])):out.add(l);break
 return out
higher=[]
for E in valid:
 gen,a=eventgen(E);rank=len(gen)
 if rank<3:continue
 m,core=peel(a);v=len(core);es=[core[i][j]for i,j in combinations(range(v),2)if core[i][j]]
 if rank>=4:higher.append((gen,1,m,core,0)) # lower
 if v==1:higher.append((gen,-1,m,core,2))
 else:
  for l in cycles(core):higher.append((gen,-1,m,core,l))
nh=len(higher)
N=21+no+nt+nh
wordrows=[]
for E in valid:
 wordrows.append((list(E)+[21+no+k for k,e in enumerate(triples) if all(i in E for i in e)]+[21+no+nt+k for k,(e,sign,*_) in enumerate(higher) if sign==1 and all(i in E for i in e)],
                  [21+k for k,(i,j,*_) in enumerate(options) if i in E and j in E]+[21+no+nt+k for k,(e,sign,*_) in enumerate(higher) if sign==-1 and all(i in E for i in e)]))
def geometry(i,j):
 a,b=events[i];x,y=events[j];s=sorted({a,b,x,y})
 if len(s)==3:return s[1]-s[0],s[2]-s[1],False
 A,B,E,J=s
 if b<x or y<a:return B-A,J-E,False
 if (a,b)==(A,J) or (x,y)==(A,J):return B-A+J-E,E-B,False
 return J-A,0,True
geometry_cache={(i,j):geometry(i,j) for i,j in pairs}

def secant(l,q,lo,hi):
 def f(x):return sum(x**(l-1-k)*(-q)**k for k in range(l))
 if l%2==0:return f(lo),f(hi)
 def deriv(x):return sum((l-1-k)*x**(l-2-k)*(-q)**k for k in range(l-1))
 p=min(hi,max(lo,F(3,5)*q));g=deriv(p)
 return max(F(0),f(p)+min(g*(lo-p),g*(hi-p))),max(f(lo),f(hi))

def ceil_sqrt(x):
 assert x>=0
 S=10**9
 z=isqrt(x.numerator*S*S//x.denominator)
 if z*z*x.denominator<x.numerator*S*S:z+=1
 return F(z,S)

def feasible_box(n,box):
 a,b,c,d=box
 # ordered Bloch covariance fractions x>=y>=z>=0, x+y+z=1
 a=max(a,c,F(1,3));b=min(b,1)
 c=max(c,(1-b)/2,0);d=min(d,b,1-a,F(1,2))
 if a>b or c>d or a+c>1 or b+2*d<1:return None
 zlo=max(0,1-b-d);zhi=min(d,1-a-c)
 if zlo>zhi:return None
 q=F(2,n-2);f=F(n,n-2)
 return [(f*a-q,f*b-q),(f*c-q,f*d-q),(f*zlo-q,f*zhi-q)]
def poly_mul(a,b):
 z=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]+=x*y
 return z
def spec_pair(n,l,g,q):
 C=(q*(n-1)-1)/n
 def f(l):
  d=[C*(-q)**(l-1-k)for k in range(l)]
  d[0]+=F(1,n)+F(n-1,n)*(-q)**l
  return d
 P=[x/(n*C) for x in poly_mul([q,F(1)],poly_mul(f(l),f(g)))]
 coeff={};const=F(0);a=F(n-6,3*(n-2))
 for k,x in enumerate(P):
  if k==0:const+=3*x
  elif k==1:const+=3*a*x
  else:
   coeff[k]=n*x
   const-=x*(1+(n-4)*(-q)**k)
 return coeff,const

def harmonic_beta(ls,w):
 aa=[1/max(F(1,10**6),l)for l in ls]
 def valid(b):
  if sum(w[j]*aa[i]for i in range(3)for j in range(3)if i!=j)<6*b:return False
  for i in range(3):
   j,k=[x for x in range(3)if x!=i];d=w[i]*aa[i]-b
   M=d+w[j]*aa[i]+w[i]*aa[j]+w[j]*aa[j]-3*b
   N=d+w[k]*aa[i]+w[i]*aa[k]+w[k]*aa[k]-3*b
   if min(M,N)<0 or M*N<d*d:return False
  return True
 L=F(0);U=max(aa)*max(w)
 for _ in range(25):
  b=(L+U)/2
  if valid(b):L=b
  else:U=b
 return L

def thirdbound(n,ls,FF):
 M3=max(F(0),FF-FF*FF/(n*n))
 for w in [(1,1,1),(1,1,0),(1,0,1),(0,1,1),(1,2,0),(2,1,0),(1,2,1),(2,1,1),(1,1,2),(1,2,2),(2,1,2),(2,2,1),(1,0,0),(0,1,0),(0,0,1)]:
  beta=harmonic_beta(ls,w)
  if beta>0:M3=min(M3,sum(wj*(l-l*l/n) for wj,l in zip(w,ls))/beta)
 return M3
def weighted_tensor(n,ls,h,k,M3):
 aa=[1/max(F(1,10**6),l)for l in ls]
 H=max(0,max(a*b for a in h for b in k));best=H*M3
 if best<=0:return best
 W0=[h[i]*k[i]for i in range(3)]
 W2={(i,j):h[j]*k[j]+h[i]*k[j]+h[j]*k[i]for i in range(3)for j in range(3)if i!=j}
 W3=sum(h[i]*k[j]for i in range(3)for j in range(3)if i!=j)
 for w in [(1,1,1),(1,1,0),(1,0,1),(0,1,1),(1,2,0),(2,1,0),(1,2,1),(2,1,1),(1,1,2),(1,2,2),(2,1,2),(2,2,1)]:
  C0=[w[i]*aa[i]for i in range(3)]
  C2={(i,j):w[j]*aa[i]+w[i]*aa[j]+w[j]*aa[j]for i in range(3)for j in range(3)if i!=j}
  C3=sum(w[j]*aa[i]for i in range(3)for j in range(3)if i!=j)
  budget=sum(wj*(l-l*l/n)for wj,l in zip(w,ls))
  if budget<=0:continue
  def valid(B):
   if B*C3<W3:return False
   for i in range(3):
    j,k=[x for x in range(3)if x!=i];d=B*C0[i]-W0[i]
    M=d+B*C2[i,j]-W2[i,j];N=d+B*C2[i,k]-W2[i,k]
    if min(M,N)<0 or M*N<d*d:return False
   return True
  U=best/budget
  if not valid(U):continue
  L=F(0)
  for _ in range(22):
   b=(L+U)/2
   if valid(b):U=b
   else:L=b
  best=min(best,U*budget)
 return best
# Outward dyadic arithmetic, exactly integer throughout.
class I:
 S=1<<40
 def __init__(self,x=0,y=None,raw=False):
  if isinstance(x,I): self.lo,self.hi=x.lo,x.hi;return
  if raw:self.lo,self.hi=x,y;assert x<=y;return
  y=x if y is None else y
  self.lo=x*self.S//1;self.hi=-((-y*self.S)//1)
 @classmethod
 def cast(cls,x):return x if isinstance(x,cls)else cls(x)
 def __add__(a,b):
  b=I.cast(b);return I(a.lo+b.lo,a.hi+b.hi,True)
 __radd__=__add__
 def __neg__(a):return I(-a.hi,-a.lo,True)
 def __sub__(a,b):return a+-I.cast(b)
 def __rsub__(a,b):return I.cast(b)+-a
 def __mul__(a,b):
  b=I.cast(b);s=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi]
  return I(min(s)//I.S,-((-max(s))//I.S),True)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=I.cast(b);assert b.lo>0
  s=[F(x*I.S,y)for x in [a.lo,a.hi]for y in [b.lo,b.hi]]
  return I(min(s)//1,-((-max(s))//1),True)
 def __rtruediv__(a,b):return I.cast(b)/a
 def __pow__(a,n):
  if n==0:return I(1)
  if n==1:return a
  if n%2==0:
   b=a**(n//2);l=0 if b.lo<=0<=b.hi else min(b.lo*b.lo,b.hi*b.hi);h=max(b.lo*b.lo,b.hi*b.hi)
   return I(l//I.S,-((-h)//I.S),True)
  return a*(a**(n-1))
 @property
 def lower(a):return F(a.lo,I.S)
 @property
 def upper(a):return F(a.hi,I.S)
def imax(*a):
 a=[I.cast(x)for x in a];return I(max(x.lo for x in a),max(x.hi for x in a),True)
def imin(*a):
 a=[I.cast(x)for x in a];return I(min(x.lo for x in a),min(x.hi for x in a),True)
def isqroot(a):
 return I(isqrt(max(0,a.lo)*I.S),isqrt(max(0,a.hi)*I.S)+1,True)

def oldinterval(n,box):
 fb=feasible_box(n,box);ls=[I((n-2)*l+2,(n-2)*h+2)for l,h in fb];q=I(F(2,n-2))
 # PSD bounds use exact upper eigenvalues, right budgets use concavity maximum.
 ranges=[(max(F(0),x.lower),min(F(n),x.upper))for x in ls]
 lamhi=[u for l,u in ranges]
 def budget(w):
  return sum(wj*(x-x*x/n)for wj,(l,u)in zip(w,ranges)for x in [min(u,max(l,F(n,2)))])
 ws=[(1,1,1),(1,1,0),(1,0,1),(0,1,1),(1,2,0),(2,1,0),(1,2,1),(2,1,1),(1,1,2),(1,2,2),(2,1,2),(2,2,1)]
 bb=[(w,budget(w))for w in ws]
 rho=imax(q,(ls[0]-2)/(n-2));qq=(n+ls[0]-4)/((n-2)**2);off=(n-4+imax(ls[0]-4,4-ls[-1]))/((n-2)**2)
 rs=[(l-2)/(n-2)for l in ls];FF=sum(l**2 for l in ls);FF=I(max(FF.lower,F(n*n,3)),min(FF.upper,F(n*n)))
 M3=max(F(0),(FF-FF**2/(n*n)).upper)
 for w,B in bb:
  beta=harmonic_beta(lamhi,w)
  if beta>0:M3=min(M3,B/beta)
 cu=((n*n+3*FF+M3)-8*n)/(n*(n-2)**3)
 mu={l:(1+sum(r**l for r in rs)+(n-4)*(-q)**l)/n for l in range(2,8)}
 h={l:[sum((z-2)**(l-1-j)*I(-2)**j for j in range(l))for z in ls]for l in range(2,6)}
 di={l:[I(F(1,n))+F(n-1,n)*(-q)**l+v/((n-2)**l)for v in h[l]]for l in range(2,6)}
 ds={l:sum(lam*v**2/n for lam,v in zip(ls,di[l])) for l in range(2,6)}
 def cap(g,o):
  return q if g==1 else (off if o else qq) if g==2 else I(F(1,n))+rho**(g-2)*(qq-F(1,n))
 @lru_cache(8)
 def diag(l,g,s):
  A=imax(0,ds[l]-mu[l]**2);B=imax(0,ds[g]-mu[g]**2)
  ub=imin(mu[l]*cap(g,False),mu[g]*cap(l,False),mu[l]*mu[g]+rho**s*isqroot(A*B))
  if s==0 and all(((di[l][i]-di[l][j])*(di[g][i]-di[g][j])).lo>=0 for i,j in combinations(range(3),2)):
   ub=imin(ub,sum(lam*a*b/n for lam,a,b in zip(ls,di[l],di[g])))
  return ub
 def wt(h,k):
  aa=[1/max(F(1,10**6),l)for l in lamhi]
  H=max(F(0),max((a*b).upper for a in h for b in k));best=H*M3
  if best<=0:return best
  W0=[(h[i]*k[i]).upper for i in range(3)]
  W2={(i,j):(h[j]*k[j]+h[i]*k[j]+h[j]*k[i]).upper for i in range(3)for j in range(3)if i!=j}
  W3=sum(h[i]*k[j]for i in range(3)for j in range(3)if i!=j).upper
  for w,B in bb:
   C0=[w[i]*aa[i]for i in range(3)]
   C2={(i,j):w[j]*aa[i]+w[i]*aa[j]+w[j]*aa[j]for i in range(3)for j in range(3)if i!=j}
   C3=sum(w[j]*aa[i]for i in range(3)for j in range(3)if i!=j)
   if B<=0:continue
   def good(b):
    if b*C3<W3:return False
    for i in range(3):
     j,k=[x for x in range(3)if x!=i];d=b*C0[i]-W0[i]
     M=d+b*C2[i,j]-W2[i,j];N=d+b*C2[i,k]-W2[i,k]
     if min(M,N)<0 or M*N<d*d:return False
    return True
   U=best/B
   if not good(U):continue
   L=F(0)
   for _ in range(18):
    p=(L+U)/2
    if good(p):U=p
    else:L=p
   best=min(best,U*B)
  return best
 @lru_cache(8)
 def two_one(g):
  A=sum(l**2*v for l,v in zip(ls,h[g]));B=sum(l*v for l,v in zip(ls,h[g]))
  return ((1-(-q)**g)/n*(n*n+FF-4*n)/((n-2)**2)+(2*A+wt([I(1)]*3,h[g])-4*B)/((n-2)**(g+2)))/n
 @lru_cache(8)
 def one_ab(a,b):
  A=(1-(-q)**a)*(n-2)**a/n;B=(1-(-q)**b)*(n-2)**b/n
  ma=sum(l*v/n for l,v in zip(ls,h[a]));mb=sum(l*v/n for l,v in zip(ls,h[b]))
  va=imax(0,sum(l*v**2/n for l,v in zip(ls,h[a]))-ma**2);vb=imax(0,sum(l*v**2/n for l,v in zip(ls,h[b]))-mb**2)
  sa=sum(l**2*v for l,v in zip(ls,h[a]));sb=sum(l**2*v for l,v in zip(ls,h[b]));sc=sum(l**2*v*w for l,v,w in zip(ls,h[a],h[b]))
  lower=(A+ma)**2 if a==b else (A+ma)*(B+mb)-isqroot(va*vb)
  return (A*B*n*n+A*sb+B*sa+sc+wt(h[a],h[b])-2*n*lower)/(n*(n-2)**(1+a+b))
 def oldpair(i,j):
  a,b=events[i];x,y=events[j];ss=sorted({a,b,x,y});l,g,cross=geometry_cache[i,j]
  if not cross:
   sep=x-b if b<x else a-y if y<a else 0
   return diag(l,g,sep).upper
  lens=sorted(ss[k+1]-ss[k]for k in range(3));a,b,c=lens
  if c==1:return cu.upper
  tot=a+b+c;u=imin(*(mu[tot-j]*cap(j,a==1)for j in lens))
  if a==b==1:u=imin(u,two_one(c))
  elif a==1:u=imin(u,one_ab(b,c))
  return u.upper
 rm=imax(0,(n-4-imax(ls[0]-4,4-ls[-1]))/((n-2)**2)).lower
 return oldpair,rm,mu
@lru_cache(8)
def coeffs(n,box):
 fb=feasible_box(n,box)
 if fb is None:return None
 q=F(2,n-2);v={};L={};U={};C0=(q*(n-1)-1)/n
 def minpow(l,lo,hi):
  return lo**l if l%2 else F(0) if lo<=0<=hi else min(lo**l,hi**l)
 def maxpow(l,lo,hi):return max(lo**l,hi**l)
 for l in range(2,9):
  v[l]=max(F(0),(1+sum(minpow(l,lo,hi)for lo,hi in fb)+(n-4)*(-q)**l)/n)
  mean=F(-1,n-1);t=mean if l%2==0 else q*(F(1,2)if l==3 else F(7,10))
  old=max(F(0),F(1,n)+F(n-1,n)*(t**l+l*t**(l-1)*(mean-t)))
  vl=min(secant(l,q,lo,hi)[0]for lo,hi in fb);vu=max(secant(l,q,lo,hi)[1]for lo,hi in fb)
  base=F(1,n)+F(n-1,n)*(-q)**l
  L[l]=max(old,base+C0*vl,0);U[l]=max(F(0),min(q,base+C0*vu))
 L[0]=U[0]=F(1);L[1]=U[1]=F(0)
 def ent(l):
  if l==1:return q
  if l%2==0:return min(q,U[l])
  return min(q,ceil_sqrt(U[l-1]*U[l+1]))
 co=[[F(0)]*N for _ in range(6)];constant=[F(0)]*N
 op,rm,mu=oldinterval(n,box)
 for j,(a0,b0) in enumerate(events):co[b0-a0-2][j]=F(1)
 for k,(i,j,t,l,g) in enumerate(options):
  j1=21+k;L1,L2,cross=geometry_cache[i,j]
  if t==0:
   omit=L1-l if cross else L2 if l==L1 else L1
   b=ent(omit) if cross else U[omit]
   co[l-2][j1]-=b
  elif t==1:
   b=U[g];a0=L[l];co[l-2][j1]-=b;co[g-2][j1]-=a0;constant[j1]+=a0*b
  elif t==2:
   co[l-2][j1]-=q*(1-2*v[l]);constant[j1]-=q*v[l]**2
  elif t==3:
   d,c0=spec_pair(n,l,g,q)
   for k,x in d.items():co[k-2][j1]-=x
   constant[j1]-=c0
  elif t==10:
   constant[j1]-=op(i,j)
  else:
   from rowbounds import exact_rowbound
   a0,b0=events[i];x,y=events[j];ss=sorted((a0,b0,x,y));lens=[ss[k+1]-ss[k] for k in range(3)]
   lens=sorted(lens)
   ms=[F(1),F(6,5),F(4,3),F(7,5),F(3,2),F(8,5),F(17,10)]
   if t<10:ws=[F(1,3)]*3
   else:
    wopts=[(F(2,3),F(2,3),F(9,4)),(F(3,4),F(3,4),F(16,9)),(F(1,2),F(1,2),F(4)),(F(4,9),F(3,2),F(3,2)),(F(1,4),F(2),F(2)),(F(9,16),F(4,3),F(4,3)),(F(1,2),F(1),F(2)),(F(2,3),F(1),F(3,2)),(F(3,4),F(1),F(4,3)),(F(4,5),F(1),F(5,4)),(F(4,9),F(1),F(9,4))]
    ws=[w/3 for w in wopts[t-11]]
   for k,w in zip(lens,ws):
    cap=max(F(1,n),ent(k))
    if k<=3:
     if t<10:A0=cap*ms[t-5];B0=exact_rowbound(n,A0,cap,diagzero=(k==1))
     else:
      cand=[(cap*m,exact_rowbound(n,cap*m,cap,diagzero=(k==1)))for m in ms]
      A0,B0=min(cand,key=lambda z:z[0]*v[2*k]+z[1])
     co[2*k-2][j1]-=w*A0
     constant[j1]-=w*B0
     if min(lens)==1 and k>=2:constant[j1]+=w*v[k]**3
    else:
     constant[j1]-=w*cap*cap
     if min(lens)==1:constant[j1]+=w*v[k]**3
 for k,e in enumerate(descs):constant[21+no+k]=triple_bound(n,q,v,e) if e[0]<=5 else (F(1,(n-1)**e[1])*(F(n-2,2)-1)**2/((n-2)*F(n-2,2)) *v[4]**(3 if e[0]!=8 else 2) * ((F(n-2,2)-1)**2/((n-2)*F(n-2,2)) if e[0]==6 else F(1,n-1) if e[0]==8 else 1))
 for k,e in enumerate(descs):
  fac=F(1,(n-1)**e[1]);kind=e[0]
  if kind>=6:
   b=fac*rm*rm*v[4] if kind==6 else fac*rm*v[4]**2
   constant[21+no+k]=max(constant[21+no+k],b)
 # Improve original triple leaf factors using exact pointwise row second-moment lower bound.
 baseL=max(F(1,n-1),L[2]);baseU=U[2]
 for k,e in enumerate(descs):
  leaf=e[1]
  if leaf:constant[21+no+k]*=(baseL*(n-1))**leaf
 for k,(gen,sign,m,core,l) in enumerate(higher):
  j=21+no+nt+k;leaf=sum(e-1 for e in m);vtx=len(core)
  es=[core[i][j]for i,j in combinations(range(vtx),2)if core[i][j]]
  if sign==1:
   fac=baseL**leaf
   if vtx==1:
    r=max(m)-1;constant[j]=baseL**(leaf-r)*v[2]**r
   elif len(es)==vtx:
    R=max(es);s=vtx*R-sum(es);j0=sum(x>1 for x in es)
    if R==1:constant[j]=fac*v[vtx]
    else:constant[j]=fac*max(v[vtx]**R/(n-1)**((vtx-1)*(R-1))/q**s,v[vtx]**R/n**((j0-1)*(R-1))/q**(s-(vtx-j0)*(R-1)))
   elif vtx==4 and len(es)==5:
    R=max(es);s=5*R-sum(es);base=v[3]**2
    single=[(i,k)for i,k in combinations(range(vtx),2)if core[i][k]==1];comps=[{i}for i in range(vtx)]
    for i,k in single:
     u=next(j for j,g in enumerate(comps)if i in g);w=next(j for j,g in enumerate(comps)if k in g)
     if u!=w:comps[u]|=comps[w];comps.pop(w)
    constant[j]=fac*max(base**R/n**((vtx-1)*(R-1))/q**s,base**R/n**((len(comps)-1)*(R-1))/q**sum(R-x for x in es if x>1))
  else:
   fac=prod(min(q**(r-1),q**(r-2)*baseU) if r>=2 else F(1) for r in m)
   if vtx==1:
    r=max(m);other=list(m);other.remove(r)
    fac=prod(min(q**(r0-1),q**(r0-2)*baseU) if r0>=2 else F(1) for r0 in other)
    co[0][j]-=fac*q**(r-2)
   else:co[l-2][j]-=fac*q**(sum(es)-vtx)
 return co,constant,[v[l] for l in range(2,8)]

def upper_moments(n,box):
 q=F(2,n-2);fb=feasible_box(n,box)
 return [max(F(0),min(F(1),(1+sum(max(lo**l,hi**l)for lo,hi in fb)+(n-4)*(-q)**l)/n))for l in range(2,8)]
def target(n):return 1-F(prod(range(n-7,n+1)),n*(n-2)**7)
def exact_row(n,box,row,require=True):
 co,c,v=coeffs(n,box)
 w=[0]*N
 for j,k in row:
  assert 0<=j<N and k>=0 and w[j]==0;w[j]=k
 c0=[sum(x*y for x,y in zip(a,w) if y) for a in co]
 u=upper_moments(n,box)
 assert all(a<=b for a,b in zip(v,u))
 den=max(max(sum(w[j] for j in pos)-sum(w[j] for j in neg) for pos,neg in wordrows),1)
 assert all(sum(w[j] for j in pos)-sum(w[j] for j in neg)<=den*bool(E) for E,(pos,neg) in zip(valid,wordrows))
 gain=(sum(x*(y if x>=0 else z) for x,y,z in zip(c0,v,u))+sum(x*y for x,y in zip(c,w) if y))/den
 if require:assert gain>target(n),(n,box,float(gain-target(n)))
 return gain-target(n),den
def verify_tree(n,box,tree):
 if tree is None:
  assert feasible_box(n,box) is None
  return []
 if tree[0]=='leaf':
  return [exact_row(n,box,tree[1])[0]]
 axis=tree[0];assert axis in [0,2]
 low,high=box[axis:axis+2];mid=(low+high)/2
 A=list(box);B=list(box);A[axis+1]=mid;B[axis]=mid
 return verify_tree(n,tuple(A),tree[1])+verify_tree(n,tuple(B),tree[2])
