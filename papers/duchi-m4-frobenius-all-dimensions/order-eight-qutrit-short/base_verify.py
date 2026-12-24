#!/usr/bin/env python3
"""Integer partition and exact rational bound replay. No LP solver or floating point needed."""
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path
from math import prod
import sympy as sp
m=8;events=[(i,j) for i in range(m) for j in range(i+2,m)]
def partitions(n):
 if n==0:yield []
 else:
  for z in partitions(n-1):
   for i in range(max(z,default=-1)+2):
    if not z or z[-1]!=i:yield z+[i]
valid=[frozenset(i for i,(a,b) in enumerate(events) if p[a]==p[b]) for p in partitions(m)]
assert len(valid)==877
pairs=[(i,j) for i,j in combinations(range(21),2) if any(i in x and j in x for x in valid)];assert len(pairs)==180
def choices(i,j):
 a,b=events[i];x,y=events[j];s=sorted({a,b,x,y})
 if len(s)==3:l,g=s[1]-s[0],s[2]-s[1]
 else:
  A,B,E,J=s
  if b<x or y<a:l,g=B-A,J-E
  elif (a,b)==(A,J) or (x,y)==(A,J):l,g=B-A+J-E,E-B
  else:
   z=[B-A,E-B,J-E];out=set()
   for a in range(3):
    v=z[a];w=[z[b] for b in range(3) if a!=b];L=sum(w)
    out.add((0,L,0))
    if v-1 in w:out.add((2,L,0))
   return out
 return {(1,l,g),(1,g,l),(0,l,0),(0,g,0)}

def quotient(e):
 groups=[{i} for i in range(m)]
 for j in e:
  a,b=events[j];i=next(i for i,g in enumerate(groups) if a in g);k=next(i for i,g in enumerate(groups) if b in g)
  if i!=k:groups[i]|=groups[k];groups.pop(k)
 lab=[next(j for j,g in enumerate(groups) if i in g) for i in range(m)]
 assert len(groups)==5 and all(a!=b for a,b in zip(lab,lab[1:]))
 a=[[0]*5 for _ in range(5)]
 for i,j in zip(lab,lab[1:]):a[i][j]+=1;a[j][i]+=1
 return a

def desc(e):
 a=quotient(e);leaf=0
 while len(a)>1:
  deg=[sum(x>0 for x in row) for row in a]
  if min(deg)!=1:break
  i=deg.index(1);leaf+=sum(a[i])-1
  a=[[v for j,v in enumerate(row) if j!=i] for k,row in enumerate(a) if k!=i]
 if len(a)==1:return (0,leaf,0,0,0,0)
 deg=[sum(x>0 for x in row) for row in a];ds=sorted(deg)
 if all(x==2 for x in deg):
  l=len(a);v=[a[i][j] for i,j in combinations(range(l),2) if a[i][j]];r=max(v);j=sum(x>1 for x in v)
  return (1,leaf,l,r,l*r-sum(v),j)
 if len(a)==4:
  assert ds==[2,2,3,3]
  doubled=[(i,j) for i,j in combinations(range(4),2) if a[i][j]==2]
  if not doubled:assert max(map(max,a))==1;return (4,leaf,0,0,0,0)
  assert len(doubled)==1 and max(map(max,a))==2
  i,j=doubled[0];return (2 if deg[i]==deg[j]==3 else 3,leaf,0,0,0,0)
 assert len(a)==5 and leaf==0 and sum(map(sum,a))==14
 if ds in ([2,2,2,2,4],[2,2,2,4,4],[2,2,3,3,4]):
  assert max(map(max,a))==(2 if ds==[2,2,2,2,4] else 1);return (3,0,0,0,0,0)
 assert ds==[2,2,2,3,3] and max(map(max,a))==2
 p,t=[i for i in range(5) if deg[i]==3]
 if not a[p][t]:return (5,0,0,0,0,0)
 k=next(i for i in range(5) if i not in [p,t] and a[p][i] and a[t][i])
 if max(a[p][k],a[t][k])==2:return (6,0,0,0,0,0)
 if a[p][t]==2:return (7,0,0,0,0,0)
 return (8,0,0,0,0,0)

def tangent(l,q,mean,local=False):
 t=mean if l%2==0 else (q*(F(1,2) if l==3 and local else F(7,10)) if local else max(mean,F(7,10)*q))
 if l%2:assert l*q*t**(l-1)+(l-1)*t**l>=q**l
 return t**l+l*t**(l-1)*(mean-t)
def moments(n):
 q=F(3,n-3);mean=F(n-12,4*(n-3))
 v={l:max(F(0),(1+8*tangent(l,q,mean)+(n-9)*(-q)**l)/n) for l in range(2,8)}
 def amin(l):return F(0) if l<=1 else max(F(0),F(1,n)+F(n-1,n)*tangent(l,q,F(-1,n-1),True))
 return q,v,amin

def pair_bound(t,l,g,q,v,amin):
 if t==0:return {l:q},F(0)
 if t==1:
  b=q*(1-amin(g-1));a=amin(l);coeff={l:b};coeff[g]=coeff.get(g,F(0))+a
  return coeff,-a*b
 assert t==2
 return {l:q*(1-2*v[l])},q*v[l]**2

def triple_bound(n,q,v,e):
 kind,leaf,l,r,s,j=e;fac=F(1,(n-1)**leaf)
 if kind==0:return fac
 if kind==1:
  if j==0:return fac*v[l]
  old=v[l]**r/F((n-1)**((l-1)*(r-1)))/q**s
  new=v[l]**r/F(n**((j-1)*(r-1)))/q**(s-(l-j)*(r-1))
  return fac*max(old,new)
 if kind==2:return fac*v[3]**2/(n-1)
 if kind==3:return fac*v[3]**3
 if kind==4:return fac*v[3]**2
 if kind==5:return fac/n**3
 L=F(n-3,3);c=(L-1)**2/((n-2)*L)
 if kind==6:return fac*c*c*v[4]**3
 if kind==7:return fac*c*v[4]**3
 assert kind==8
 return fac*c*v[4]**2/(n-1)

def main():
 data=[list(map(int,l.split())) for l in Path('certs.txt').read_text().splitlines()]
 S,nr,no,nt=data[0];assert S==10000000 and nr==12 and no==579 and nt==350
 options=[tuple(z) for z in data[1:1+no]];triples=[tuple(z) for z in data[1+no:1+no+nt]]
 assert len(set(options))==no and all((i,j) in pairs and (t,l,g) in choices(i,j) for i,j,t,l,g in options)
 assert len(set(triples))==nt and all(len(set(e))==3 and any(all(i in E for i in e) for E in valid) for e in triples)
 descs=[desc(e) for e in triples];count=0
 for n,row in enumerate(data[1+no+nt:],17):
  assert row[0]==n and n<=28;row=row[1:];assert len(row)==21+no+nt and min(row)>=0
  for E in valid:
   val=sum(row[i] for i in E)-sum(row[21+k] for k,(i,j,*v) in enumerate(options) if i in E and j in E)+sum(row[21+no+k] for k,e in enumerate(triples) if all(i in E for i in e))
   assert val<=S*bool(E);count+=1
  q,v,amin=moments(n);coef={l:F(0) for l in range(2,8)};const=F(0)
  for w,(a,b) in zip(row,events):coef[b-a]+=w
  for w,(i,j,t,l,g) in zip(row[21:21+no],options):
   p,c=pair_bound(t,l,g,q,v,amin)
   for k,a in p.items():coef[k]-=w*a
   const-=w*c
  assert all(a>=0 for a in coef.values()),coef
  gain=(sum(coef[k]*v[k] for k in coef)+const+sum(w*triple_bound(n,q,v,e) for w,e in zip(row[21+no:],descs)))/S
  target=1-F(prod(range(n-7,n+1)),n*(n-3)**7)
  assert gain>target
  print(n,'certified gap >', (gain-target)*10**6//1,'/10^6')
 assert count==nr*877 and len(data)==1+no+nt+nr
 # Independent no-reversal pair charges for n≥29.
 ch=[0]*8
 for i,j in pairs:
  u,v=events[i];x,y=events[j];ch[abs(u-x) if v==y else (v-u if v<y else y-x)]+=1
 assert ch==[0,0,75,52,32,16,5,0]
 n,t=sp.symbols('n t');q=3/(n-3);a=(n-12)/(4*(n-3))
 assert all(2*(8-l)*(29-3)>=3*ch[l] for l in range(2,8))
 ub=1-sum((2*(8-l)-q*ch[l])*(1+8*a**l+(n-9)*(-q)**l)/n/3 for l in range(2,8))
 gap=sp.factor(sp.prod(n-j for j in range(8))/n**8-(1-3/n)**7*ub)
 num,den=sp.fraction(gap)
 assert all(v>=0 for v in sp.Poly(sp.expand(num.subs(n,t+29)),t).all_coeffs())
 assert all(v>=0 for v in sp.Poly(sp.expand(den.subs(n,t+29)),t).all_coeffs())
 print('Exact partition inequalities:',count,'tail n>=29:',gap)
if __name__=='__main__':main()

