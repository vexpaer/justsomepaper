"""Exact count of P-positions in Hida's Flatten game, n=1,...,200.

The floor of n*c_k is certified by alternating rational bounds. The
partition count p[k][m] uses the usual generating-function recurrence
for partitions with largest part <= k (equivalently at most k parts).
For n <= 24, compute P-positions independently from legal moves, ordered
by decreasing number of parts. No external packages or floating point.
"""
from fractions import Fraction as F

N=200
def c_floor(k,n):
 t=F(1,k); s=t; j=0
 while True:
  j+=1; t=-t/(k+j); u=s+t
  lo,hi=sorted((s*n,u*n))
  if lo.numerator//lo.denominator == hi.numerator//hi.denominator: return lo.numerator//lo.denominator
  s=u
p=[[0]*(N+1) for _ in range(N+1)];p[0][0]=1
for k in range(1,N+1):
 p[k]=p[k-1].copy()
 for n in range(k,N+1): p[k][n]+=p[k][n-k]
a=[sum(p[k][m] for k in range(1,n+1) if (m:=n-k*(c_floor(k,n)+1))>=0) for n in range(1,N+1)]
def parts(n,maxpart):
 if not n:yield ()
 else:
  for k in range(min(n,maxpart),1-1,-1):
   for t in parts(n-k,k):yield (k,)+t
def move(x,y):
 k,l=len(x),len(y)
 return l>k and all(y[i]<=x[i] for i in range(k)) and all(y[i]==x[-1] for i in range(k-1,l-1)) and (y[-1]>=x[-1] or all(z==x[-1] for z in y[:-1]))
tests=0
for n in range(1,25):
 ps=sorted(parts(n,n),key=len,reverse=True); P=[]
 for x in ps:
  pred=not any(move(x,y) for y in P)
  cert=x[-1]>c_floor(len(x),n)
  assert pred==cert,(n,x,pred,cert)
  if pred:P.append(x)
  tests+=1
 assert len(P)==a[n-1]
print('PASS:', tests, 'positions independently checked against the original move rules; 200 exact terms.')
print(''.join(f'{i} {v}\n' for i,v in enumerate(a,1)), end='')
