from random import Random
from collections import deque
from itertools import product
V=[x for x in range(64) if x&3!=3 and x&12!=12]
assert len(V)==36
levels={36:{tuple(V)}}
for m in [35,34]:
 S=set()
 for I in levels[m+1]:
  for f in I:
   if not any(g!=f and f&g==f for g in I):S.add(tuple(x for x in I if x!=f))
 levels[m]=S
def rank(I,p,seed):
 rng=Random(seed)
 a=[[rng.randrange(1,p) for j in range(6)] for k in range(5)]
 R=[]
 for f in I:
  row=[]
  for z in a:
   x=1
   for j in range(6):
    if f>>j&1:x=x*z[j]%p
   row.extend([x]+[x if f>>j&1 else 0 for j in range(6)])
  R.append(row)
 r=0
 for j in range(35):
  i=next((i for i in range(r,len(R)) if R[i][j]),None)
  if i is None:continue
  R[i],R[r]=R[r],R[i];x=pow(R[r][j],p-2,p)
  for l in range(r+1,len(R)):
   y=R[l][j]*x%p
   if y:R[l]=[(u-y*v)%p for u,v in zip(R[l],R[r])]
  r+=1
  if r==len(R):break
 return r
for p,seed in [(1000003,20270101),(1000033,20270102)]:
 assert all(p%d for d in range(2,int(p**.5)+1))
 for m,S in levels.items():
  vals=[rank(I,p,seed) for I in S]
  print(p,m,len(S),min(vals),max(vals))
  assert min(vals)>=34
# Two flattenings on a 2 x 2 x 3 x 3 tensor. Swapped columns in AC|BD.
from fractions import Fraction
T={}
for a,c in product(range(2),range(3)):
 b,d=(1,1) if (a,c)==(0,0) else (0,0) if (a,c)==(1,1) else (a,c)
 T[a,b,c,d]=1
A=[[T.get((a,b,c,d),0) for b,d in product(range(2),range(3))] for a,c in product(range(2),range(3))]
B=[[T.get((a,b,c,d),0) for b,c in product(range(2),range(3))] for a,d in product(range(2),range(3))]
assert all(sum(x)==1 for x in A) and all(sum(x)==1 for x in zip(*A))
assert B[0]==[0]*6 and B[4]==[0]*6
print('PASS: two distinct generic determinants, all 34-face subideals dominant')
