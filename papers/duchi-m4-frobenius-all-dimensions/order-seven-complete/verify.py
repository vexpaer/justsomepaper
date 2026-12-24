#!/usr/bin/env python3
"""Exact combinatorial checks for two missing qubit lengths, no LP solver required."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from pathlib import Path
from math import comb
import sympy as sp
# 39-vertex Motzkin--Straus outer polytope, 24 p coordinates.
edges=list(combinations(range(4),2)); rows=[]
for i in range(6): rows.append((tuple(-int(j==i) for j in range(6)),0))
for a in range(4): rows.append((tuple(int(a in e) for e in edges),6))
for a in range(1,4): rows.append((tuple(int((i in (0,a)) != (j in (0,a))) for i,j in edges),6))
for i in range(6): rows.append((tuple(int(j!=i) for j in range(6)),8))
rows.append(((1,)*6,9))
def vertex(ids):
 a=[list(rows[i][0])+[rows[i][1]] for i in ids];prev=1
 for i in range(6):
  j=next((j for j in range(i,6) if a[j][i]),None)
  if j is None:return None
  a[i],a[j]=a[j],a[i];p=a[i][i]
  for j in range(i+1,6):
   for k in range(i+1,7):
    q,r=divmod(a[j][k]*p-a[j][i]*a[i][k],prev);assert r==0;a[j][k]=q
   a[j][i]=0
  prev=p
 x=[F(0)]*6
 for i in reversed(range(6)):x[i]=F(a[i][6]-sum(a[i][j]*x[j] for j in range(i+1,6)),a[i][i])
 if any(sum(c*v for c,v in zip(r,x))>b for r,b in rows):return None
 assert all(v.denominator==1 for v in x);return tuple(map(int,x))
old=sorted({x for ids in combinations(range(20),6) if (x:=vertex(ids)) is not None});assert len(old)==39
Path('old.txt').write_text(''.join(' '.join(map(str,p))+'\n' for p in old))
# Unbiased lattice interpolation with all pairs of lattice vectors differing by ≤1.
N=12;gs=[(a,b,c,N-a-b-c) for a in range(N+1) for b in range(N-a+1) for c in range(N-a-b+1)]
ds=[d for d in product((-1,0,1),repeat=4) if sum(d)==0];pts=set()
for g in gs:
 for d in ds:
  h=tuple(a+b for a,b in zip(g,d))
  if min(h)<0:continue
  pts.add(tuple(g[i]*h[j]+g[j]*h[i] for i,j in edges))
perms=[tuple(edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges) for p in permutations(range(4))]
reps=sorted(p for p in pts if p==min(tuple(p[j] for j in q) for q in perms))
assert len(pts)==3410 and len(reps)==192
Path('grid12.txt').write_text(f'{len(pts)} {len(reps)}\n'+''.join(' '.join(map(str,p))+'\n' for p in reps+sorted(pts)))
print('Grid vertices',len(pts),'orbit reps',len(reps),'MS vertices',len(old))
# Exact LP dual certificate check: enumerate every possible equality partition without adjacent equality.
m=7; es=[(i,j) for i in range(m) for j in range(i+2,m)]
def partitions(n):
 if n==0:yield []
 else:
  for z in partitions(n-1):
   for i in range(max(z,default=-1)+2):
    if not z or z[-1]!=i:yield z+[i]
parts=list(partitions(m));valid=[frozenset(i for i,(a,b) in enumerate(es) if p[a]==p[b]) for p in parts]
assert len(parts)==203
pairs=[(i,j) for i,j in combinations(range(15),2) if any(i in x and j in x for x in valid)]
assert len(pairs)==85
def typ(i,j):
 a,b=es[i];x,y=es[j];s=sorted({a,b,x,y})
 if len(s)==3:return (0,*sorted([s[1]-s[0],s[2]-s[1]]),0)
 A,B,E,J=s
 if b<x or y<a:return (0,*sorted([B-A,J-E]),E-B)
 if (a,b)==(A,J) or (x,y)==(A,J):return (0,*sorted([B-A+J-E,E-B]),0)
 return (1,*sorted([B-A,E-B,J-E]))
types=[typ(i,j) for i,j in pairs]
def quotient(e):
 p=list(range(7))
 def f(i):
  while p[i]!=i:i=p[i]
  return i
 for i in e:
  a,b=es[i];p[f(a)]=f(b)
 labs=[f(i) for i in range(7)];ll=sorted(set(labs));a=[[0]*len(ll) for _ in ll]
 for i,j in zip(labs,labs[1:]):
  u,v=ll.index(i),ll.index(j);a[u][v]+=1;a[v][u]+=1
 return a
def desc(e):
 a=quotient(e);assert len(a)==4 and all(a[i][i]==0 for i in range(4));leaf=0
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
 assert len(a)==4 and sorted(deg)==[2,2,3,3]
 i,j=next((i,j) for i,j in combinations(range(4),2) if a[i][j]==2)
 assert sum(a[i][j]==2 for i,j in combinations(range(4),2))==1
 return (2 if deg[i]==deg[j]==3 else 3,leaf,0,0,0)
data=[list(map(int,l.split())) for l in Path('certs.txt').read_text().splitlines()]
scale,nr,nt=data[0];assert scale==10000 and nr==3 and nt==90
triples=[tuple(v) for v in data[1:1+nt]]
assert len(set(triples))==90 and all(len(set(t))==3 and all(0<=i<15 for i in t) and any(all(i in x for i in t) for x in valid) for t in triples)
descs=[desc(t) for t in triples];ptypes=sorted(set(types),key=lambda t:(1-t[0],t[1:]));dtypes=sorted(set(descs))
assert len(ptypes)==14 and len(dtypes)==9
coefs=data[1+nt:];assert len(coefs)==nr
out=[[scale,nr,len(ptypes),len(dtypes)],*map(list,ptypes),*map(list,dtypes)]
for row in coefs:
 assert len(row)==15+85+90 and min(row)>=0
 for E in valid:
  val=sum(row[i] for i in E)-sum(row[15+i] for i,(a,b) in enumerate(pairs) if a in E and b in E)+sum(row[100+i] for i,t in enumerate(triples) if all(j in E for j in t))
  assert val<=scale*bool(E)
 p=[sum(row[i] for i,(a,b) in enumerate(es) if b-a==l) for l in range(2,7)]
 p += [sum(row[15+i] for i,t in enumerate(types) if t==z) for z in ptypes]
 p += [sum(row[100+i] for i,t in enumerate(descs) if t==z) for z in dtypes]
 out.append(p)
assert out==[list(map(int,l.split())) for l in Path('bounds.txt').read_text().splitlines()]
print('Exact union certificate:',len(parts)*nr,'partition inequalities;',len(ptypes),'pair and',len(dtypes),'triple graph-bound types')
# n=11 conditional cut moment: exact Bernstein positivity.
a=sp.symbols('a');t=sp.symbols('t')
def bern(p,lo,hi,depth=0):
 poly=sp.Poly(sp.expand(p.subs(a,lo+(hi-lo)*t)),t);deg=poly.degree()
 coeff=[poly.nth(i) for i in range(deg+1)]
 B=[sum(coeff[j]*sp.Rational(comb(i,j),comb(deg,j)) for j in range(i+1)) for i in range(deg+1)]
 if min(B)>=0:return 1
 assert depth<15;mid=(lo+hi)/2
 return bern(p,lo,mid,depth+1)+bern(p,mid,hi,depth+1)
cnt=0;N=8
for lo,hi in [(0,2),(2,3)]:
 k=int((N-(lo+hi)/2)//2);r=N-1-k;b=N-1-2*k-a
 g=sum(sp.Integer(comb(k,j)*comb(r,4-h-j))*(1+a*(2*j+h-4+h*b)/12)**6 for h in (0,1) for j in range(5-h) if 0<=4-h-j<=r and j<=k)/comb(N,4)
 cnt+=bern(sp.Rational(5003,5000)-sp.Rational(83,2500)*a*a-g,sp.Rational(lo),sp.Rational(hi))
avg=F(5003,5000)-F(83,2500)*F(12,5);ratio=64*F(381,10000)*avg/F(9,4)
assert cnt==5 and avg==F(23023,25000) and ratio==F(5847842,5859375)<1
print('n=11 cut moment:',cnt,'Bernstein boxes; ratio <=',ratio)
