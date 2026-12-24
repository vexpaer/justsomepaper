#!/usr/bin/env python3
"""Exact word-partition certificates and tail proof for order eight."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from pathlib import Path
from math import comb
import sympy as sp
# Exact LP dual certificate check: enumerate every possible equality partition without adjacent equality.
m=8; es=[(i,j) for i in range(m) for j in range(i+2,m)]
def partitions(n):
 if n==0:yield []
 else:
  for z in partitions(n-1):
   for i in range(max(z,default=-1)+2):
    if not z or z[-1]!=i:yield z+[i]
parts=list(partitions(m));valid=[frozenset(i for i,(a,b) in enumerate(es) if p[a]==p[b]) for p in parts]
assert len(parts)==877
pairs=[(i,j) for i,j in combinations(range(21),2) if any(i in x and j in x for x in valid)]
assert len(pairs)==180
def typ(i,j):
 a,b=es[i];x,y=es[j];s=sorted({a,b,x,y})
 if len(s)==3:return (0,*sorted([s[1]-s[0],s[2]-s[1]]),0)
 A,B,E,J=s
 if b<x or y<a:return (0,*sorted([B-A,J-E]),E-B)
 if (a,b)==(A,J) or (x,y)==(A,J):return (0,*sorted([B-A+J-E,E-B]),0)
 return (1,*sorted([B-A,E-B,J-E]))
types=[typ(i,j) for i,j in pairs]
def quotient(e):
 p=list(range(8))
 def f(i):
  while p[i]!=i:i=p[i]
  return i
 for i in e:
  a,b=es[i];p[f(a)]=f(b)
 labs=[f(i) for i in range(8)];ll=sorted(set(labs));a=[[0]*len(ll) for _ in ll]
 for i,j in zip(labs,labs[1:]):
  u,v=ll.index(i),ll.index(j);a[u][v]+=1;a[v][u]+=1
 return a
def desc(e):
 a=quotient(e);assert len(a)==5 and all(a[i][i]==0 for i in range(5));leaf=0
 while len(a)>1:
  deg=[sum(x>0 for x in r) for r in a]
  if min(deg)!=1:break
  i=deg.index(1);leaf+=sum(a[i])-1
  a=[[v for j,v in enumerate(r) if j!=i] for k,r in enumerate(a) if k!=i]
 if len(a)==1:return (0,leaf,0,0,0)
 deg=[sum(x>0 for x in r) for r in a]
 if all(d==2 for d in deg):
  l=len(a);v=[a[i][j] for i,j in combinations(range(l),2) if a[i][j]];m=max(v)
  return (1,leaf,l,m,l*m-sum(v))
 ds=sorted(deg)
 if len(a)==4 and ds==[2,2,3,3]:
  doubled=[(i,j) for i,j in combinations(range(4),2) if a[i][j]==2]
  if len(doubled)==0 and max(map(max,a))==1:return (4,leaf,0,0,0)
  assert len(doubled)==1 and max(map(max,a))==2
  i,j=doubled[0];return (2 if deg[i]==deg[j]==3 else 3,leaf,0,0,0)
 assert len(a)==5 and leaf==0
 if ds in ([2,2,2,2,4],[2,2,2,4,4],[2,2,3,3,4]):
  if ds==[2,2,2,2,4]:assert max(map(max,a))==2 and sum(map(sum,a))==14
  else:assert max(map(max,a))==1
  return (3,leaf,0,0,0)
 assert ds==[2,2,2,3,3] and max(map(max,a))==2 and sum(map(sum,a))==14
 p,t=[i for i in range(5) if deg[i]==3]
 if not a[p][t]:return (5,leaf,0,0,0)
 k=next(i for i in range(5) if i not in [p,t] and a[p][i] and a[t][i])
 return (6 if max(a[p][k],a[t][k])==2 else 7,leaf,0,0,0)
data=[list(map(int,l.split())) for l in Path('certs8.txt').read_text().splitlines()]
scale,nn,nt=data[0];assert scale==30000 and nn==13 and nt==350
triples=[tuple(v) for v in data[1:1+nt]]
assert len(set(triples))==350 and all(len(set(t))==3 and all(0<=i<21 for i in t) and any(all(i in x for i in t) for x in valid) for t in triples)
descs=[desc(t) for t in triples];ptypes=sorted(set(types),key=lambda t:(1-t[0],t[1:]));dtypes=sorted(set(descs))
assert len(ptypes)==24 and len(dtypes)==17
out=[[scale,nn,len(ptypes),len(dtypes)],*map(list,ptypes),*map(list,dtypes)]
idx=1+nt;cnt=0
for n in range(18,31):
 nn_,nr=data[idx];idx+=1;assert n==nn_ and nr>0
 out.append([n,nr])
 for row in data[idx:idx+nr]:
  assert len(row)==21+180+350 and min(row)>=0
  for E in valid:
   val=sum(row[i] for i in E)-sum(row[21+i] for i,(a,b) in enumerate(pairs) if a in E and b in E)+sum(row[201+i] for i,t in enumerate(triples) if all(j in E for j in t))
   assert val<=scale*bool(E)
   cnt+=1
  p=[sum(row[i] for i,(a,b) in enumerate(es) if b-a==l) for l in range(2,8)]
  p += [sum(row[21+i] for i,t in enumerate(types) if t==z) for z in ptypes]
  p += [sum(row[201+i] for i,t in enumerate(descs) if t==z) for z in dtypes]
  out.append(p)
 idx+=nr
assert idx==len(data)
assert out==[list(map(int,l.split())) for l in Path('bounds8.txt').read_text().splitlines()]
print('Exact order-eight union certificate:',cnt,'partition inequalities;',len(ptypes),'pair and',len(dtypes),'triple graph-bound types')
