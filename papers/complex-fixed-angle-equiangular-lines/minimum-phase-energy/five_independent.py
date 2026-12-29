"""Second exact interval traversal, all 72 ordered triples and four signs; no symmetry dedup."""
from fractions import Fraction as F
from itertools import combinations,product
E=list(combinations(range(5),2))
def inv(M):
 a=[list(r)+[F(i==j) for j in range(3)] for i,r in enumerate(M)]
 for i in range(3):
  q=a[i][i];assert q>0
  a[i]=[z/q for z in a[i]]
  for j in range(3):
   if i!=j:
    q=a[j][i];a[j]=[x-q*y for x,y in zip(a[j],a[i])]
 return [row[3:] for row in a]
def pen(l):
 # independent exact lower bound via one-variable dual of water-filling.
 # Each test h gives lower bound sum max(l,h)^2+2h*(2-sum max(l,h)).
 # Include every possible water level from sorted lower endpoints.
 l.sort();ans=F(4,5)
 for j in range(1,6):
  h=(2-sum(l[j:]))/j
  b=[max(h,v) for v in l]
  ans=max(ans,sum(v*v for v in b)+2*h*(2-sum(b)))
 return ans
count=0;depth=0
for j,h in product(range(1,10),repeat=2):
 if j==h:continue
 edge=[E[0],E[j],E[h]]
 D=[[int(i==a)-int(i==b) for a,b in edge] for i in range(5)]
 M=[[F(i==j)-F(sum(row[i]*row[j] for row in D),5) for j in range(3)] for i in range(3)]
 U=inv(M)
 assert all(sum(M[i][a]*U[a][j] for a in range(3))==int(i==j) for i in range(3) for j in range(3))
 for signs in product((1,-1),repeat=2):
  signs=(1,)+signs;W=[[U[i][j]*signs[i]*signs[j] for j in range(3)] for i in range(3)]
  stack=[((F(0),)*3,(F(3,4),)*3,0)]
  while stack:
   l,h,d=stack.pop();count+=1;depth=max(depth,d)
   L=[v*v for v in l];H=[min(v*v,F(1,2)) for v in h]
   if any(L[i]>H[i] for i in range(3)) or l[1]>h[0] or l[2]>h[1] or sum(L)>1:continue
   q=sum(W[i][i]*L[i] for i in range(3))+sum(2*min(W[i][j]*l[i]*l[j],W[i][j]*h[i]*h[j]) for i,j in combinations(range(3),2))
   if q>1:continue
   # Independent, looser upper bound on fourth moment.
   upper=H[0]**2+H[1]**2+H[2]*max(0,1-L[0]-L[1])
   lower=pen([sum(abs(D[i][j])*L[j] for j in range(3)) for i in range(5)])
   if 2*upper-lower/5<F(38,75):continue
   if d>=60:raise AssertionError((edge,signs,l,h))
   i=d%3;mid=(l[i]+h[i])/2
   v=list(h);v[i]=mid;w=list(l);w[i]=mid
   stack.extend([(l,tuple(v),d+1),(tuple(w),h,d+1)])
 print('ordered edges',edge,'nodes',count,'depth',depth,flush=True)
print('PASS',288,'ordered signed cases;',count,'exact nodes; maximum depth',depth)
