from fractions import Fraction
from itertools import combinations
from math import log2
def rank(A):
 a=[list(map(Fraction,r)) for r in A];r=0
 if not a:return 0
 for j in range(len(a[0])):
  i=next((i for i in range(r,len(a)) if a[i][j]),None)
  if i is None:continue
  a[r],a[i]=a[i],a[r]
  u=a[r][j]
  a[r]=[x/u for x in a[r]]
  for i in range(r+1,len(a)):
   t=a[i][j]
   if t:a[i]=[x-t*y for x,y in zip(a[i],a[r])]
  r+=1
  if r==len(a):break
 return r
def row(i,d=3):return [1]+[(i>>j)&1 for j in range(d)]
sums=blocks=0
for mask in range(1,1<<8):
 S=[i for i in range(8) if mask>>i&1]
 while S:
  B=[]
  for i in sorted(S,reverse=True):
   if rank([row(j) for j in B+[i]])>len(B):B.append(i)
  r=len(B);best=sum(B)
  assert r>=1+(len(S)-1).bit_length()
  for C in combinations(S,r):
   if rank([row(j) for j in C])==r:
    assert sum(C)<=best
    if sum(C)==best:assert set(C)==set(B)
    sums+=1
  S=[i for i in S if i not in B];blocks+=1
print('Exact 0/1 affine matroid checks',255,'families',blocks,'greedy blocks',sums,'basis comparisons')
def g(n):return 1+(n-1).bit_length()
B=0;rows=[]
for k in range(1,100001):
 n=B+1;old=B
 while n-g(n)<=B:n+=1
 B=n-1
 assert B-g(B)<=old and B+1-g(B+1)>old
 if k<=10 or k in (100,1000,10000,100000):
  s=1
  while 2**s<=k*(s+1):s+=1
  U=k*(s+1)+1
  assert B+1<=U
  rows.append((k,B+1,U))
print('100000 exact recurrence steps')
for row in rows:print(*row)
