from itertools import combinations,product
from math import prod
from pathlib import Path
import re
A=[5,11,17,23,29,41,47,53,59,71,83,89]; P=[7,13,19,31,37,43,61,67,73,79,97,103]; EX={55,85,115}
Pext=[p for p in range(109,242) if p%3==1 and all(p%d for d in range(2,p) if d*d<=p)]
checks=0
def ck(x):
 global checks
 if not x:raise ArithmeticError(checks)
 checks+=1
def normzero(v):ck(len(set(v))==1)
for q in A:
 inv6=pow(6,-1,q);inv2=pow(2,-1,q)
 def Q(a,b):return (a*a+a*b+b*b)*inv6%q
 for g,h in [(0,0),(1,0),(0,1),(1,1),(2,3)]:
  for k in [0,1,2,3,q-2,q-1]:
   H=[0]*q
   for a,b in product(range(q),repeat=2):H[(Q(g-a,h-b)+k*Q(a,b)+(h*a-g*b)*inv2)%q]+=1
   if k==q-1:H[0]-=q*q if (g,h)==(0,0) else 0
   else:
    tau=(k-3)*pow(k+1,-1,q)%q
    H[tau*Q(g,h)%q]+=q
   normzero(H)
for p in Pext:
 lam=next(x for x in range(2,p) if (x*x+x+1)%p==0);inv2=pow(2,-1,p);mu=(lam+1)*pow(2*(lam-1),-1,p)%p
 ck((12*mu*mu+1)%p==0)
 labels=[0,1,2]+[2+x for x in sorted({1,2,3,p//2,p-1})]
 def shell(j):
  if j==0:return [(0,0)]
  if j==1:return [(a,0) for a in range(1,p)]
  if j==2:return [(0,b) for b in range(1,p)]
  return [(x,(j-2)*pow(x,-1,p)%p) for x in range(1,p)]
 for i,j in product(labels,repeat=2):
  c,d=shell(i)[0];H=[0]*p;K=[0]*p
  for a,b in shell(j):H[(-mu*(c-a)*(d-b)+(a*d-c*b)*inv2)%p]+=1
  if j==0:K[-mu*c*d%p]+=1
  elif i==0:K[0 if j<=2 else -mu*(j-2)%p]+=p-1
  elif i<=2 and j<=2:K[0]+=p-1 if i==j else -1
  elif i<=2 or j<=2:K[-mu*(max(i,j)-2)%p]-=1
  else:
   s,r=i-2,j-2
   for x in range(1,p):K[(-mu*(s+r)+(mu+inv2)*s*x+(mu-inv2)*r*pow(x,-1,p))%p]+=1
  normzero([a-b for a,b in zip(H,K)])
s=Path('replay.out').read_text()
actual={}
for M,L in re.findall(r'\[PASS\] (?:M|q|p)=\s*(\d+).*?L_lift >= (\d+\.\d+)',s):
 m=int(M);v=int(L.replace('.',''));ck(v*v>3*10**10);ck(m not in actual);actual[m]=v
expected=set(A)|{prod(t) for t in combinations(A[:7],3)}|{prod(t) for t in combinations(A[:5],4)}|{prod(A[:5])}|set(Pext)
ck(set(actual)==expected);ck(len(actual)==66)
base=[]
for r in range(6):
 for b in combinations(A[:5],r):
  B=prod(b)
  for k in range(1<<len(P)):
   split=[P[i] for i in range(len(P)) if k>>i&1]
   A0=prod(split)
   ok=(not b and any(p*q!=91 for p,q in combinations(split,2))) or (r in (1,3,4,5) and B in actual) or (r==2 and (B not in EX or bool(split)))
   if not ok:base.append((A0,B))
   checks+=1
ck(len(base)==17)
ck(set(base)=={(1,1),(91,1)}|{(p,1) for p in P}|{(1,e) for e in EX})
print('PASS',checks,'exact independent coefficient, threshold, subset checks; certified conservative coverage',2**17-len(base),'/',2**17)
