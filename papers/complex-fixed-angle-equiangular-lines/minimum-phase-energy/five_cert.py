"""Exact interval certificate: no Q maximizer for k=5 has max coordinate squared <=1/2."""
from fractions import Fraction as F
from itertools import combinations,product
import sympy as sp
E=list(combinations(range(5),2))
def incidence(e,i):return int(e[0]==i)-int(e[1]==i)
def P(e,f):return F(int(e==f))-F(sum(incidence(e,i)*incidence(f,i) for i in range(5)),5)
def water(l):
 a=sorted(l)
 for j in range(1,6):
  h=(2-sum(a[j:]))/j
  if j==5 or h<=a[j]:return sum(max(x,h)**2 for x in a)
 raise AssertionError
patterns={}
for j,h in product(range(1,10),repeat=2):
 if j==h:continue
 edges=[E[0],E[j],E[h]]
 rows=sorted(tuple(int(i in e) for e in edges) for i in range(5))
 # Orientations are retained in inverse; under vertex relabeling changes of orientation
 # are exhausted by four signs with the first positive. Deduplicate by incidence rows.
 key=tuple(rows)
 if key in patterns:continue
 U=sp.Matrix([[P(e,f) for f in edges] for e in edges]).inv()
 patterns[key]=[[F(U[i,j]) for j in range(3)] for i in range(3)]
target=F(38,75) # exact Q_star at k=5
N=0;worst=0
for inc,U in sorted(patterns.items()):
 for sign in product((1,-1),repeat=2):
  sg=(1,)+sign
  W=[[U[i][j]*sg[i]*sg[j] for j in range(3)] for i in range(3)]
  stack=[((F(0),)*3,(F(3,4),)*3,0)]
  while stack:
   lo,hi,dep=stack.pop();N+=1;worst=max(worst,dep)
   l=[v*v for v in lo];h=[min(v*v,F(1,2)) for v in hi]
   if any(l[i]>h[i] for i in range(3)) or lo[1]>hi[0] or lo[2]>hi[1] or sum(l)>1:continue
   # Lower bound of signed ellipsoid. P_sub positive definite, diagonals positive.
   e=sum(W[i][i]*l[i] for i in range(3))
   for i,j in combinations(range(3),2):
    e+=2*W[i][j]*(lo[i]*lo[j] if W[i][j]>=0 else hi[i]*hi[j])
   if e>1:continue
   # Upper fourth moment; residual coordinates each have square <= third.
   # Convex functions in first two squares attain maxima at interval corners.
   # Since actual s+t<=1, increase u to upper h[2], then maximize separately.
   r=h[2]+sum(max(l[i]**2-h[2]*l[i],h[i]**2-h[2]*h[i]) for i in (0,1))
   pen=water([sum(row[i]*l[i] for i in range(3)) for row in inc])
   if 2*r-pen/5<target:continue
   if dep>=54:raise AssertionError((inc,sg,lo,hi,2*r-pen/5))
   i=max(range(3),key=lambda j:hi[j]-lo[j]);mid=(hi[i]+lo[i])/2
   a=list(hi);a[i]=mid;b=list(lo);b[i]=mid
   stack.append((lo,tuple(a),dep+1));stack.append((tuple(b),hi,dep+1))
  print('pattern',inc,'signs',sg,'nodes cumulative',N,'depth max',worst,flush=True)
print('PASS',len(patterns)*4,'ordered signed incidence types; exact box nodes',N,'depth',worst)
