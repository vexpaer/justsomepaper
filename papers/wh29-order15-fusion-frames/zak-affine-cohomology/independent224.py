from fractions import Fraction as F
from collections import Counter
from itertools import product
# exact finite-field actions on Zak fibres; derive cocycle dimension using nilpotent lines.
Ncase=0; signatures=set(); minc1=10**6; nonlinear=0
for p in [3,5,7,11,13,17,19,23]:
 squares={i*i%p for i in range(1,p)}
 for nu in range(1,p):
  if nu in squares:continue
  for u,v in product(range(p),repeat=2):
   n=Counter((x*y%p,(-(x*x+nu*y*y)*pow(2,-1,p)+u*x+v*y)%p) for x,y in product(range(p),repeat=2))
   cnt=Counter(n.values());N=p*p
   assert max(n.values())<=4 and sum(n.values())==N and sum(k*k for k in n.values())==2*N-1
   assert cnt[1]==1+3*cnt[3]+8*cnt[4]
   if u or v:
    assert cnt[1]>=4
    minc1=min(minc1,cnt[1]);signatures.add((p,tuple(sorted(cnt.items()))))
   else:assert cnt=={1:1,2:(N-1)//2}
   Ncase+=1
# all ranks reproduce exact DP via marginal greedy (integer box constraints).
tests=0
for p,sg in signatures:
 N=p*p
 n=[i for i,c in sg for j in range(c)]
 for m in [1,3,5]:
  marginal=sorted(F(2*k+1,j) for j in n for k in range(m*j))
  val=F(0)
  for r,t in enumerate(marginal,1):
   val+=t
   if r==N*m:continue
   E=N*val-r*r;R=F((N-1)*r*(N*m-r),N*N*m*m-1)
   if m==1 or abs(N*m-2*r)==1 or min(r,N*m-r)<=N//4-1:assert E>R,(p,sg,m,r,E,R)
   tests+=1
print('exact fibres',Ncase,'nonzero signatures',len(signatures),'minimum c1',minc1,'rank replays',tests)
