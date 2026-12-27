from fractions import Fraction as F
from itertools import product
def skew(i,j):
 return [[int((a,b)==(i,j))-int((a,b)==(j,i)) for b in range(4)] for a in range(4)]
def lin(A,B,s=1):
 return [[A[i][j]+s*B[i][j] for j in range(4)] for i in range(4)]
def mul(A,B):
 return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def rank(A):
 A=[list(map(F,a)) for a in A];r=0
 if not A:return 0
 for j in range(len(A[0])):
  p=next((i for i in range(r,len(A)) if A[i][j]),None)
  if p is None:continue
  A[r],A[p]=A[p],A[r]
  for i in range(r+1,len(A)):
   t=A[i][j]/A[r][j]
   if t:A[i]=[a-t*b for a,b in zip(A[i],A[r])]
  r+=1
  if r==len(A):break
 return r
def flat(A):return sum(A,[])
I=[[int(i==j) for j in range(4)] for i in range(4)]
L=[lin(skew(0,1),skew(2,3)),lin(skew(0,2),skew(1,3),-1),lin(skew(0,3),skew(1,2))]
R=[lin(skew(0,1),skew(2,3),-1),lin(skew(0,2),skew(1,3)),lin(skew(0,3),skew(1,2),-1)]
Z=L+R
assert rank(list(map(flat,Z)))==6
for U in (L,R):
 for i in range(3):
  assert mul(U[i],U[i])==[[-x for x in r] for r in I]
  for j in range(i+1,3):
   assert lin(mul(U[i],U[j]),mul(U[j],U[i]))==[[0]*4 for _ in range(4)]
   assert mul(U[i],U[j]) in [U[3-i-j],[[-x for x in r] for r in U[3-i-j]]]
for A,B in product(L,R):assert mul(A,B)==mul(B,A)
basis=[flat(I)]+[flat(a) for a in Z]+[flat(mul(a,b)) for a,b in product(L,R)]
assert rank(basis)==16
assert all(sum(x*y for x,y in zip(a,b))==4*(i==j) for i,a in enumerate(basis) for j,b in enumerate(basis))
for p,q in product(range(7),repeat=2):
 h=max(0,p+q-6)
 bound=p*q-max(0,h*(h+1)//2-1)
 obs=rank([flat(mul(a,b)) for a,b in product(Z[:p],Z[6-q:])])
 assert obs==bound,(p,q,obs,bound)
print('PASS: 49 exact rectangular dimensions, all attained by signed self-dual basis')
