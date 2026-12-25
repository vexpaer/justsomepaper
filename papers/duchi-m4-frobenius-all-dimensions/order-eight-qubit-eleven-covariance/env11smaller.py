#!/usr/bin/env python3
"""Exact polynomial-envelope replay for eight-row mixtures when excluded sum has norm <=2."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from functools import lru_cache
# All exact maxima may be supplied; any omitted patterns are bounded by monotone table.
import sys
def read():
 evidence=json.loads(Path('triangle_certificate.json').read_text());M={}
 for key,z in evidence.items():
  a,b=map(int,key.split(','))
  if '--replay' in sys.argv:
   ss=Path(f'tri{a}-{b}.log').read_text().splitlines()[-1].split()
   assert ss[:3]==['MAX',str(a),str(b)] and int(ss[3])==z['max'] and int(ss[ss.index('prefix')+1])==z['prefixes'] and int(ss[ss.index('leaves')+1])==z['partial_paths']
  M[a,b]=z['max']
 assert len(M)==45
 return M
M=read()
U={(a,b):min(v for (i,j),v in M.items()if i<=a and j>=b)for a in range(9)for b in range(9-a)}
class P(dict):
 def __init__(self,x=0):
  if isinstance(x,dict):super().__init__((k,F(v))for k,v in x.items()if v)
  else:super().__init__({(0,0):F(x)}if x else {})
 @staticmethod
 def cast(x):return x if isinstance(x,P)else P(x)
 def __add__(a,b):
  b=P.cast(b);d=dict(a)
  for k,v in b.items():d[k]=d.get(k,0)+v
  return P(d)
 __radd__=__add__
 def __neg__(a):return P({k:-v for k,v in a.items()})
 def __sub__(a,b):return a+-P.cast(b)
 def __rsub__(a,b):return P.cast(b)+-a
 def __mul__(a,b):
  b=P.cast(b);d={}
  for (i,j),v in a.items():
   for (k,l),w in b.items():key=(i+k,j+l);d[key]=d.get(key,0)+v*w
  return P(d)
 __rmul__=__mul__
 def __truediv__(a,b):return P({k:v/F(b)for k,v in a.items()})
 def __pow__(a,k):
  if k==0:return P(1)
  if k%2==0:return (a**(k//2))*(a**(k//2))
  return a*(a**(k-1))
S=P({(1,0):1});u=P({(0,1):1})
def dist(ps):
 a=[P(1)]
 for p in ps:
  r=[P(0)for _ in range(len(a)+1)]
  for i,q in enumerate(a):
   r[i]=r[i]+q*(1-p);r[i+1]=r[i+1]+q*p
  a=r
 return a
def exp(a0,a1,b0,b1,s,p,q):
 A=dist([s/2]*a0+[p]*a1);B=dist([s/2]*b0+[q]*b1)
 return sum(x*y*U[i,j]for i,x in enumerate(A)for j,y in enumerate(B))
def tobern(p):
 n=max((i for i,j in p),default=0);m=max((j for i,j in p),default=0)
 # sequential coefficient transforms
 a=[[sum(p.get((i,j),0)*F(comb(k,i),comb(n,i))for i in range(k+1))for j in range(m+1)]for k in range(n+1)]
 return [[sum(a[k][j]*F(comb(l,j),comb(m,j))for j in range(l+1))for l in range(m+1)]for k in range(n+1)]
def split1(a):
 n=len(a);l=[a[0]];r=[a[-1]]
 while len(a)>1:a=[(a[i]+a[i+1])/2 for i in range(len(a)-1)];l.append(a[0]);r.append(a[-1])
 return l,r[::-1]
def split(a,axis):
 if axis==0:
  a=list(map(list,zip(*a)));b,c=zip(*(split1(x)for x in a));return list(map(list,zip(*b))),list(map(list,zip(*c)))
 b,c=zip(*(split1(x)for x in a));return b,c
count=0;minc=None;cases=0
# Upper envelope in dot g=s²/2−1. F-min average g=-1/9, g²=7/27.
def env(s):
 g=s*s/2-1
 return 472+20*s*s+F(107,20)*s**4
def cert(a,dep=0):
 global count,minc
 mn=min(v for row in a for v in row)
 if mn>=0:
  count+=1;minc=mn if minc is None else min(mn,minc);return
 if dep>=18:raise ValueError(('FAIL',float(mn)))
 axis=dep%2
 for b in split(a,axis):cert(b,dep+1)
for a0 in range(9):
 for a1 in range(9-a0):
  for b0 in range(9-a0-a1):
   for b1 in range(9-a0-a1-b0):
    # s in [0,2]; q=s*(s+a0-b0+a1*w)/(2*b1), p=s*w/2.
    if a1 and b1:
     # lower max(0,(b0-a0-s)/a1), upper min(1,(b1+b0-a0-s)/a1)
     # all breakpoints integral since counts integral.
     for lo,hi in [(F(0),F(1)),(F(1),F(2))]:
      mid=(lo+hi)/2
      l=(b0-a0-mid)/a1;h=(b1+b0-a0-mid)/a1
      if max(F(0),l)>min(F(1),h):continue
      s=lo+(hi-lo)*S
      L=P(0)if l<=0 else (b0-a0-s)/a1
      H=P(1)if h>=1 else (b1+b0-a0-s)/a1
      w=L+(H-L)*u;p=s*w/2;q=s*(s+a0-b0+a1*w)/(2*b1)
      cases+=1
      try:cert(tobern(env(s)-exp(a0,a1,b0,b1,s,p,q)))
      except ValueError as e:raise ValueError((a0,a1,b0,b1,lo,hi,e))
     for end in (F(0),F(1),F(2)):
      l=max(F(0),F(b0-a0-end,a1));h=min(F(1),F(b1+b0-a0-end,a1))
      if l>h:continue
      s=P(end);w=l+(h-l)*u;p=s*w/2;q=s*(s+a0-b0+a1*w)/(2*b1)
      cases+=1;cert(tobern(env(s)-exp(a0,a1,b0,b1,s,p,q)))
    elif b1:
     lo=max(F(0),F(b0-a0));hi=min(F(2),F(b1+b0-a0))
     if lo>hi:continue
     s=lo+(hi-lo)*S;q=s*(s+a0-b0)/(2*b1);cases+=1;cert(tobern(env(s)-exp(a0,a1,b0,b1,s,P(0),q)))
    elif a1:
     lo=max(F(0),F(b0-a0-a1));hi=min(F(2),F(b0-a0))
     if lo>hi:continue
     s=lo+(hi-lo)*S;p=s*(b0-a0-s)/(2*a1);cases+=1;cert(tobern(env(s)-exp(a0,a1,b0,b1,s,p,P(0))))
    else:
     s=F(b0-a0)
     if not 0<=s<=2:continue
     s=P(s);cases+=1;cert(tobern(env(s)-exp(a0,a1,b0,b1,s,P(0),P(0))))
# at s=0 every probability zero even if infeasible after division by s, envelope checks it separately.
assert env(P(0))[(0,0)]>=U[0,0]
print('CERTIFIED',len(M),'exact table entries',cases,'common-interior domains',count,'Bernstein boxes min',minc,float(minc))

