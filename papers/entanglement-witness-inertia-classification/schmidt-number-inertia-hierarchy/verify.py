"""Supplementary exact checks, not a replacement for the general proofs."""
from itertools import combinations,product
from math import comb,isqrt
from random import Random
import numpy as np
count=0
def ck(condition):
 global count
 if not condition: raise ArithmeticError(count)
 count+=1
def diagrams(m,n):
 # weakly decreasing m row lengths up to n, from increasing stars-and-bars positions
 for c in combinations(range(m+n),m):
  yield tuple(reversed([c[i]-i for i in range(m)]))
def cap(m,n,k,r):
 M,N=sorted((m-k,n-k));s=r//k-k
 if not M or s<2:return 0
 if s<=2*M:return s*s//4
 if s<=M+N:return M*(s-M)
 return M*N
def brute(m,n,k,r):
 return max([0]+[x*y for x in range(m-k+1) for y in range(n-k+1) if k*(k+x+y)<=r])
for m in range(1,10):
 for n in range(m,10):
  D=m*n; M0=[{} for _ in range(m+1)]
  for l in diagrams(m,n):
   R=sum(l)
   ck(all(0<=j<=n for j in l) and all(l[i]>=l[i+1] for i in range(m-1)))
   for k in range(1,m+1):
    interior=sum(max(0,j-k) for j in l[k:])
    B=R-interior
    M0[k][R]=min(M0[k].get(R,D),B)
    if interior:
     a=sum(j>k for j in l);b=l[k]
     ck(B>=k*(a+b-k))
     ck(interior<=(a-k)*(b-k))
     if B%k==0 and interior==cap(m,n,k,B):
      ck(B==k*(a+b-k) and interior==(a-k)*(b-k))
      ck(l==tuple([b]*a+[0]*(m-a)))
  for k in range(1,m+1):
   M,N=m-k,n-k;J=M*N
   observed=0
   for r in range(D+1):
    c=cap(m,n,k,r);ck(c==brute(m,n,k,r))
    for q in range(D-r+1):
     yes=q<=c
     via=M0[k][r+q]<=r
     ck(yes==via)
     if q and yes:observed+=1
   closed=k*(M*(M-1)*(4*M+1)//6+M*(N-M)*(M+N-1)//2)+J*(J+1)//2
   ck(observed==closed)
   if m>k:
    ck(cap(m,n,k,k*(k+2)-1)==0);ck(cap(m,n,k,k*(k+2))>=1)
    for a in range(k+1,m+1):
     for b in range(k+1,n+1):
      diag=[sum(i+j==d for i in range(a) for j in range(b)) for d in range(a+b-1)]
      ck(sum(max(l-k,0) for l in diag)==(a-k)*(b-k))
print('Ferrers exhaustive sizes through 9x9, all Schmidt levels, counts, rigidity and diagonal dimensions:',count,flush=True)
# Independent finite-field Jacobian rank checks of selected coordinate projections.
# For UV factorization, derivative coordinate (i,j) has U(i,l) or V(l,j)
# at the parameter corresponding to the other factor.
P=1009;rng=Random(20270101)
def rank(a):
 a=np.array(a,dtype=np.int64)%P
 if a.ndim!=2:return 0
 nr,nc=a.shape;r=0
 for c in range(nc):
  inds=np.flatnonzero(a[r:,c])
  if len(inds)==0:continue
  i=r+int(inds[0])
  if i!=r:a[[r,i]]=a[[i,r]]
  a[r,c:]=a[r,c:]*pow(int(a[r,c]),-1,P)%P
  inds=np.flatnonzero(a[r+1:,c])+r+1
  if len(inds):a[inds,c:]=(a[inds,c:]-a[inds,c,None]*a[r,c:][None,:])%P
  r+=1
  if r==nr:break
 return r
for m in range(1,7):
 for n in range(m,7):
  for k in range(1,m+1):
   # At the pivot point diag(I_k,0), projection Jacobian has exactly B independent rows.
   # Additional generic UV points test the same dimension using exact modular rank.
   for a in diagrams(m,n):
    if not sum(a):continue
    coords=[(i,j) for i,l in enumerate(a) for j in range(l)]
    target=sum(i<k or j<k for i,j in coords)
    U=np.array([[int(i==l) for l in range(k)] for i in range(m)],dtype=np.int64)
    V=np.array([[int(j==l) for j in range(n)] for l in range(k)],dtype=np.int64)
    def jac(U,V):
     J=np.zeros((len(coords),k*(m+n)),dtype=np.int64)
     for s,(i,j) in enumerate(coords):
      for l in range(k):
       J[s,i*k+l]=V[l,j];J[s,m*k+l*n+j]=U[i,l]
     return J
    ck(rank(jac(U,V))==target)
    if rng.randrange(5)==0:
     U=np.array([[rng.randrange(P) for l in range(k)] for i in range(m)])
     V=np.array([[rng.randrange(P) for j in range(n)] for l in range(k)])
     ck(rank(jac(U,V))<=target)
print('PASS',count,'exact independent assertions')
