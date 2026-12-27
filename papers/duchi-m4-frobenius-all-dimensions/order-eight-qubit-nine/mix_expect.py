#!/usr/bin/env python3
"""Exact expectation bound for the mixed directed degree penalty table."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
# Read exact mixed maxima (or a verified upper table).
needed={(0,b)for b in (0,1,2,3,4,8)}|{(1,b)for b in (1,2,3,4,7)}|{(2,b)for b in (1,2,3,4)}
import sys
evidence=json.loads(Path('mixed_certificate.json').read_text())
M={}
for a,b in needed:
 entry=evidence[f'{a},{b}']
 if '--replay' in sys.argv:
  s=Path(f'mix{a}-{b}.log').read_text().splitlines()[-1].split()
  assert s[:3]==['MAX',str(a),str(b)] and int(s[3])==entry['max']
  assert int(s[s.index('prefix')+1])==entry['prefixes'] and int(s[s.index('leaves')+1])==entry['partial_paths']
 M[a,b]=entry['max']
U={(a,b):min(v for (i,j),v in M.items()if i<=a and j>=b)for a in range(9)for b in range(9-a)}
# Polynomial coefficient lists in power basis (exact Fraction).
def add(a,b):
 r=[F(0)]*max(len(a),len(b))
 for i,x in enumerate(a):r[i]+=x
 for i,x in enumerate(b):r[i]+=x
 return r
def neg(a):return [-x for x in a]
def mul(a,b):
 r=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]+=x*y
 return r
def scale(a,b):return [x*b for x in a]
def dist(ps):
 a=[[F(1)]]
 for p in ps:
  r=[[F(0)]for _ in range(len(a)+1)]
  for i,q in enumerate(a):
   r[i]=add(r[i],mul(q,add([F(1)],neg(p))))
   r[i+1]=add(r[i+1],mul(q,p))
  a=r
 return a
def exp(a0,a1,b0,b1,p,q):
 A=dist([[F(1,2)]]*a0+[p]*a1);B=dist([[F(1,2)]]*b0+[q]*b1)
 v=[F(0)]
 for i,x in enumerate(A):
  for j,y in enumerate(B):v=add(v,scale(mul(x,y),F(U[i,j])))
 return v
def evaluate(p,x):return sum(v*x**i for i,v in enumerate(p))
def transform(a,lo,hi):
 return [sum(a[i]*comb(i,j)*lo**(i-j)*(hi-lo)**j for i in range(j,len(a))) for j in range(len(a))]
def bern(a):
 n=len(a)-1
 return [sum(a[j]*F(comb(i,j),comb(n,j))for j in range(i+1))for i in range(n+1)]
# Exact bound all feasible common-interior cases; one-dimensional Bernsteins.
B=F(474);boxes=0;cases=0;maxcoef=F(0)
def cert(a,lo,hi,depth=0):
 global boxes,maxcoef
 v=max(bern(transform(a,lo,hi)))
 if v<=B:
  boxes+=1;maxcoef=max(maxcoef,v);return
 if depth>=18:raise ValueError((a,lo,hi,float(v)))
 mid=(lo+hi)/2
 cert(a,lo,mid,depth+1);cert(a,mid,hi,depth+1)
for a0 in range(9):
 for a1 in range(9-a0):
  for b0 in range(9-a0-a1):
   for b1 in range(9-a0-a1-b0):
    c=F(1+a0-b0,2)
    # b1*q-a1*p = c
    if a1 and b1:
     lo=max(F(0),-c/a1);hi=min(F(1,2),(F(b1,2)-c)/a1)
     if lo>hi:continue
     p=[F(0),F(1)];q=[c/b1,F(a1,b1)]
    elif a1:
     p0=-c/a1
     if not 0<=p0<=F(1,2):continue
     lo=hi=F(0);p=[p0];q=[F(0)]
    elif b1:
     q0=c/b1
     if not 0<=q0<=F(1,2):continue
     lo=hi=F(0);p=[F(0)];q=[q0]
    else:
     if c:continue
     lo=hi=F(0);p=q=[F(0)]
    cases+=1;cert(exp(a0,a1,b0,b1,p,q),lo,hi)
print('MAXIMA',M)
print('UPPER TABLE',U)
print('CERTIFIED',cases,'common-interior cases;',boxes,'Bernstein boxes; largest upper coefficient',maxcoef,float(maxcoef),'<',B)
assert maxcoef<=B
