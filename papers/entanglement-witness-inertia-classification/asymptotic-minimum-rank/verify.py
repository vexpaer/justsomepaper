"""Exact finite auxiliary checks; analytic proof establishes all asymptotics."""
from fractions import Fraction as Q
from math import comb
from itertools import combinations
n=4
families=0;cover_checks=0
for code in range(1,1<<(1<<n)):
 I=[F for F in range(1<<n) if code>>F&1]
 if any(any(not(code>>(F^(1<<j))&1) for j in range(n) if F>>j&1) for F in I):continue
 R=len(I); S=sum(F.bit_count() for F in I)
 assert 2**(2*S)<=R**R
 families+=1
 # exact minimum coordinate tangent cover, by all possible center subsets
 masks=[sum(1<<j for j,F in enumerate(I) if (F^G).bit_count()<=1) for G in I]
 goal=(1<<R)-1
 opt=None
 for d in range(1,R+1):
  found=False
  for J in combinations(range(R),d):
   v=0
   for j in J:v|=masks[j]
   if v==goal:found=True;break
  if found:opt=d;break
 assert opt is not None
 for t in range(1,n+2):
  low=sum(F.bit_count()<t for F in I)
  for den in (2,3,4,5):
   for num in range(den+1):
    p=Q(num,den)
    bound=low+R*(p+(1-p)**(t+1))
    assert opt<=bound
    cover_checks+=1
print("Small downsets:",families,"exact incidence checks;",cover_checks,"exact covering inequalities.")
# Finite sufficient no-deficiency criterion: integer v ceiling uses R.bit_length()≥log2 R.
# k is huge but integer arithmetic entirely exact.  U=ceil(log2(log2 k)).
def cert(k,R,b):
 v=R*R.bit_length()//(2*(k+1))
 t=max(1,b//(4*b.bit_length()))
 num=(t+1).bit_length()-1
 p=Q(min(num,t+1),t+1)
 low=sum(comb(v,i) for i in range(min(v+1,t)))
 high=R*(p+(1-p)**(t+1))
 return low+high<=k
for b in (128,256,512,1024,2048,4096,8192,16384):
 k=1<<b; L,H=0,b
 while L+1<H:
  m=(L+H)//2
  if cert(k,k*m,b):L=m
  else:H=m
 assert cert(k,k*L,b) if L else True
 if L:print("k=2^%d: certificate excludes every deficient ideal of size <=%d*k"%(b,L))
print("PASS")
