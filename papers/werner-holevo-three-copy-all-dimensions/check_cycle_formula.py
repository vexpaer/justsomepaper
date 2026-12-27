from fractions import Fraction as Q
from itertools import combinations
import random

def rank(A,p):
 if not A or not A[0]:return 0
 R=0
 for j in range(len(A[0])):
  pivot=next((k for k in range(R,len(A)) if A[k][j]%p),None)
  if pivot is None:continue
  A[R],A[pivot]=A[pivot],A[R]
  inv=pow(A[R][j],-1,p)
  for k in range(R+1,len(A)):
   q=A[k][j]*inv%p
   if q:A[k]=[(b-q*a)%p for a,b in zip(A[R],A[k])]
  R+=1
  if R==len(A):break
 return R
rng=random.Random(200217)
for n in range(4,13,2):
 for p in [2,3,5,7]:
  m=n//2;q=Q(1,p)
  for it in range(5):
   W=[[0]*n for _ in range(n)]
   for i in range(n):W[i][(i+1)%n]=W[(i+1)%n][i]=rng.randrange(1,p)
   r=rank([[W[i][j] for j in range(1,n,2)] for i in range(0,n,2)],p)
   assert r in (m-1,m)
   got=Q(0)
   for mask in range(1<<(n-1)):
    S=[i for i in range(n) if mask>>i&1];T=[i for i in range(n) if not(mask>>i&1)]
    got+=2*(-1)**len(S)*q**rank([[W[i][j] for j in T]for i in S],p)
   expr=2*(1-2*q)**m+2*(-1)**m*(q**r-2*q**m)
   assert got==expr and expr<=2*(1-q),(n,p,W,expr,got)
 print(n,'cycle formula verified in every tested prime and edge sample',flush=True)
