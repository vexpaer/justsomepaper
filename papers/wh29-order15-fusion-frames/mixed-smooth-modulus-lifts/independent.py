from itertools import combinations, product
from math import prod
from pathlib import Path
import re
A=[5,11,17,23,29,41,47,53,59,71,83,89]
P=[7,13,19,31,37,43,61,67,73,79,97,103]
EX={55,85,115}
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def normzero(v):
 ck(len(set(v))==1)
for q in A:
 inv6=pow(6,-1,q);inv2=pow(2,-1,q)
 def Q(a,b): return (a*a+a*b+b*b)*inv6%q
 for g,h in [(0,0),(1,0),(0,1),(1,1),(2,3)]:
  for k in [0,1,2,3,q-2,q-1]:
   H=[0]*q
   for a,b in product(range(q),repeat=2):
    H[(Q(g-a,h-b)+k*Q(a,b)+(h*a-g*b)*inv2)%q]+=1
   if k==q-1:
    H[0]-=q*q if (g,h)==(0,0) else 0
   else:
    tau=(k-3)*pow(k+1,-1,q)%q
    H[tau*Q(g,h)%q]+=q
   normzero(H)
for p in P+[139]:
 lam=next(x for x in range(2,p) if (x*x+x+1)%p==0)
 inv2=pow(2,-1,p);mu=(lam+1)*pow(2*(lam-1),-1,p)%p
 ck((12*mu*mu+1)%p==0)
 # Direct Weyl convolution vs split shell formula for all axial entries
 # and four-by-four sampled hyperbolic rows and columns at every prime.
 labels=[0,1,2]+[2+x for x in sorted({1,2,3,p-1})]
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
# Independent log coverage check; decimal floors are rational lower bounds
# and strict comparisons use only integer squares.
s=Path('replay.out').read_text()
actual={}
for M,L in re.findall(r'\[PASS\] M=\s*(\d+).*?L_lift >= (\d+\.\d+)',s):
 m=int(M);v=int(L.replace('.',''));ck(v*v>3*10**10);ck(m not in actual);actual[m]=v
expected={a*b for a,b in combinations(A,2) if a*b not in EX}|{p*x for p in P for x in EX}|{15985}
ck(set(actual)==expected)
covered=0;unc=[]
for mask in range(1<<len(P)):
 for a,b in combinations(A,2):
  M=a*b
  if M in actual or any(mask>>i&1 and p*M in actual for i,p in enumerate(P)):covered+=1
  else:unc.append((mask,M))
  checks+=1
ck(covered==270333 and unc==[(0,55),(0,85),(0,115)])
print("PASS",checks,"exact convolution, threshold and subset assertions")
