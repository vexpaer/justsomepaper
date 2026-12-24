#!/usr/bin/env python3
"""Exact variance/maximum-eigenvalue box certificates for short qutrit frames."""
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
no=len(options)
N=21+no+nt
# Sparse word incidences; store bitsets for fast exact wordwise replays.
wordrows=[]
for E in valid:
 wordrows.append((list(E)+[21+no+k for k,e in enumerate(triples) if all(i in E for i in e)],
                  [21+k for k,(i,j,*_) in enumerate(options) if i in E and j in E]))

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
 tl,th,rl,rh=box;q=F(3,n-3);a=F(n-12,4*(n-3))
 if tl*tl>7*(a+q)*(1-a):return None
 rl=max(rl,a+tl*tl/(7*(a+q)),a+tl/7);rh=min(rh,a+F(879,1000)*th,1)
 if rl>rh:return None
 z=ceil_sqrt(max(F(0),F(48,49)*(th*th-(rl-a)**2)))
 low=max(-q,a-F(879,1000)*th,(8*a-rh)/7-z)
 high=min(rh,(8*a-rl)/7+z)
 if low>high:return None
 return tl,th,rl,rh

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
 coeff={};const=F(0);a=F(n-12,4*(n-3))
 for k,x in enumerate(P):
  if k==0:const+=8*x
  elif k==1:const+=8*a*x
  else:
   coeff[k]=n*x
   const-=x*(1+(n-9)*(-q)**k)
 return coeff,const

@lru_cache(None)
def coeffs(n,box):
 fb=feasible_box(n,box)
 if fb is None:return None
 tl,th,rl,rh=fb;q=F(3,n-3);a=F(n-12,4*(n-3));lo=max(-q,a-F(879,1000)*th);hi=rh
 z=ceil_sqrt(max(F(0),F(48,49)*(th*th-(rl-a)**2)))
 restlo=max(lo,(8*a-rh)/7-z);resthi=min(rh,(8*a-rl)/7+z)
 lo=min(rl,restlo)
 old=moments(n)[2];v={};L={};U={}
 for l in range(2,9):
  t=a if l%2==0 else max(a,F(7,10)*max(0,-lo))
  tmp=t**l+l*t**(l-1)*(a-t)
  if l%2==0:
   tmp=max(tmp,(a*a+tl*tl/7)**(l//2))
   ext=(rl**l+7*((8*a-rl)/7)**l)/8
   ext=max(ext,(rl**l+7*max(F(0),(8*a*a+8*tl*tl/7-hi*hi)/7)**(l//2))/8)
  else:
   assert t>=0
   if lo<0:assert l*(-lo)*t**(l-1)+(l-1)*t**l>=(-lo)**l
   C=sum((k+1)*t**k*lo**(l-2-k) for k in range(l-1))
   assert C>=0
   tmp+=C*((a-t)**2+tl*tl/7)
   x=min(hi,max(rl,t))
   ext=(x**l+7*t**l+l*t**(l-1)*(8*a-x-7*t))/8
   ext+=C*max(F(0),8*((a-t)**2+tl*tl/7)-max((rl-t)**2,(hi-t)**2))/8
  if l%2:
   avg=(8*a-rh)/7
   if resthi<=0:
    lowf=restlo**l if resthi==restlo else restlo**l+(resthi**l-restlo**l)/(resthi-restlo)*(avg-restlo)
   else:
    t0=max(avg,F(7,10)*max(0,-restlo),F(0))
    lowf=t0**l+l*t0**(l-1)*(avg-t0)
   ext=max(ext,(rl**l+7*lowf)/8)
  tmp=max(tmp,ext)
  v[l]=max(F(0),(1+8*tmp+(n-9)*(-q)**l)/n)
  C=(q*(n-1)-1)/n;vl,vu=secant(l,q,lo,hi)
  base=F(1,n)+F(n-1,n)*(-q)**l
  L[l]=max(old(l),base+C*vl,F(0));U[l]=max(F(0),min(q,base+C*vu))
 L[0]=U[0]=F(1);L[1]=U[1]=F(0)
 def ent(l):
  if l==1:return q
  if l%2==0:return min(q,U[l])
  return min(q,ceil_sqrt(U[l-1]*U[l+1]))
 co=[[F(0)]*N for _ in range(6)];constant=[F(0)]*N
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
  else:
   from rowbounds import exact_rowbound
   a0,b0=events[i];x,y=events[j];ss=sorted((a0,b0,x,y));lens=[ss[k+1]-ss[k] for k in range(3)]
   mult=[F(1),F(6,5),F(4,3),F(7,5),F(3,2)][t-5]
   for k in lens:
    cap=max(F(1,n),ent(k))
    if k<=3:
     A0=cap*mult;B0=exact_rowbound(n,A0,cap,diagzero=(k==1))
     co[2*k-2][j1]-=A0/3
     constant[j1]-=B0/3
    else:constant[j1]-=cap*cap/3
 for k,e in enumerate(descs):constant[21+no+k]=triple_bound(n,q,v,e)
 return co,constant,[v[l] for l in range(2,8)]

def upper_moments(n,box):
 tl,th,rl,rh=feasible_box(n,box);q=F(3,n-3);a=F(n-12,4*(n-3))
 lo=max(-q,a-F(879,1000)*th)
 # After removing maximum, remaining seven centered variance is at most
 # (8/7)(th²-(rl-a)²), so each deviation <= sqrt(6/7 times this).
 z=ceil_sqrt(max(F(0),F(48,49)*(th*th-(rl-a)**2)))
 low=max(lo,(8*a-rh)/7-z);high=min(rh,(8*a-rl)/7+z)
 S2=8*a*a+8*th*th/7
 u=[]
 for l in range(2,8):
  if l%2==0:
   up=min(8*max(abs(lo),rh)**(l-2)*S2/8,
          rh**l+max(abs(low),abs(high))**(l-2)*max(F(0),S2-rl*rl),
          rh**l+7*max(abs(low),abs(high))**l)
  else:
   up=min(rh**(l-2)*S2,
          rh**l+max(0,high)**(l-2)*max(F(0),S2-rl*rl),
          rh**l+7*high**l)
   if high<=0:up=min(up,rh**l+7*((8*a-rl)/7)**l)
  u.append(max(F(0),min(F(1),(1+up+(n-9)*(-q)**l)/n)))
 return u

def target(n):return 1-F(prod(range(n-7,n+1)),n*(n-3)**7)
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
if __name__=='__main__':
 d=json.loads(Path('cert13.json').read_text())
 assert set(d)=={'13'}
 assert F(879,1000)**2>F(27,35)
 for n0,tree in d.items():
  n=int(n0);a=F(n-12,4*(n-3));gaps=verify_tree(n,(F(0),F(2),a,F(1)),tree)
  print(n,len(gaps),'exact leaves, word inequalities',877*len(gaps),'min gap >',min(gaps)*10**6//1,'/10^6')
