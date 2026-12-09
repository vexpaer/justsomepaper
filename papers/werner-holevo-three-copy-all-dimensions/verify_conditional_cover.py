from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
from random import Random
import numpy as np
RNG=Random(4726)

def raw_overlap(dims,a,b):
 x=list(product(*(range(d) for d in dims)))
 index={q:i for i,q in enumerate(x)}
 an=sum(v*v for v in a);bn=sum(v*v for v in b)
 out=0
 for i,u in enumerate(x):
  if not a[i]:continue
  for j,v in enumerate(x):
   if not b[j] or any(s==t for s,t in zip(u,v,strict=True)):continue
   for flag in product((0,1),repeat=len(dims)):
    w=tuple(t if z else s for s,t,z in zip(u,v,flag,strict=True))
    t=tuple(s if z else t for s,t,z in zip(u,v,flag,strict=True))
    out+=(-1)**sum(flag)*a[i]*b[j]*a[index[w]]*b[index[t]]
 return Q(out,2**len(dims)*an*bn)

def conditional_tests():
 count=0
 for dims in ((2,2,2),(2,3,2,2),(3,2,3,2),(3,3,3)):
  r=1 if len(dims)==3 else 2; rr=dims[r:]
  branches=list(product(*(range(d) for d in dims[:r])))
  outs=list(product(*(range(d) for d in rr)))
  for _ in range(12):
   aa=[]
   for x in branches:
    weight=RNG.choice([-2,-1,1,2]);u=[[RNG.choice([-2,-1,1,2]) for j in range(d)] for d in rr]
    aa.extend(weight*prod(z[j] for z,j in zip(u,y,strict=True)) for y in outs)
   b=[RNG.randrange(-2,3) for _ in aa]
   value=raw_overlap(dims,aa,b)
   assert 0<=value<=prod(Q(d-1,d) for d in dims[:r])/2**len(rr)
   count+=1
 # Conditional branches include genuine Bell and product states,
 # with different branch weights, so averaging is necessary.
 for d in (2,3):
  for A in (1,2,4,8):
   for _ in range(6):
    a=[A*int(j==k) if i==0 else int(j==k==i)
       for i,j,k in product(range(d),repeat=3)]
    b=[RNG.randrange(-2,3) for _ in a]
    prob=Q(A*A*d,A*A*d+d-1)
    bound=Q(d-1,d)*(prob*Q(d-1,2*d)+(1-prob)/4)
    assert 0<=raw_overlap([d]*3,a,b)<=bound
    count+=1
 print(count,'exact variable-weight, mixed-dimension, nonstabilizer branch inequalities')

def cover_tests():
 total=0;eq=0
 for d,n,r,exhaustive in ((3,3,1,True),(3,4,2,True),(3,5,2,False),(5,4,2,False)):
  x=np.array(list(product(range(d),repeat=n)),dtype=np.int64)
  phase=(x@x.T)%d
  phase_diff=(phase==0).astype('int64')-(phase==1).astype('int64')
  edges=[(i,j) for i,j in combinations(range(n),2) if i<r]
  graphs=list(product(range(d),repeat=len(edges))) if exhaustive else [tuple(RNG.randrange(d) for _ in edges) for _ in range(55)]
  if not exhaustive:
   graphs.extend(tuple(int(j==r+i) for i,j in edges) for _ in range(2))
  target=Q(2*(d-1),d)**r
  for g in graphs:
   A=np.zeros((n,n),dtype='int64')
   for (i,j),b in zip(edges,g,strict=True):A[i,j]=A[j,i]=b
   weights=np.count_nonzero((x!=0)|((x@A)%d!=0),axis=1)
   vals=np.array([(-1)**int(h)*(d-1)**(n-int(h)) for h in weights],dtype='int64')
   v=(phase_diff@vals)
   assert np.min(v)>=0
   mx=Q(int(max(v)),d**n)
   assert mx<=target,(d,A,mx,target)
   sharp=(not np.any(A[:r,:r])) and all(np.count_nonzero(A[:r,j])<=1 for j in range(r,n)) and all(np.count_nonzero(A[i,r:])%2==1 for i in range(r))
   assert (mx==target)==sharp,(d,A,mx,target,sharp)
   total+=1;eq+=int(sharp)
 print(total,'weighted vertex-cover spectra checked,',eq,'exact rigidity equalities')

if __name__=='__main__':
 conditional_tests()
 cover_tests()

def random_test():
 count=0
 for d,n in ((3,2),(3,3),(3,4),(5,2),(5,3),(7,3)):
  xx=np.array(list(product(range(d),repeat=n)),dtype=np.int64)
  edges=list(combinations(range(n),2))
  tot=0
  for fill in product(range(d),repeat=len(edges)):
   A=np.zeros((n,n),dtype=np.int64)
   for (i,j),z in zip(edges,fill,strict=True):A[i,j]=A[j,i]=z
   ww=np.count_nonzero((xx!=0)|((xx@A)%d!=0),axis=1)
   tot+=sum((d-1)**(n-int(k)) for k in ww)
  expect=Q(tot,d**len(edges)*(d-1)**n)
  assert expect==1+(1+Q(2,d))**n-Q(2,d)**n
  count+=d**len(edges)
 for d in range(3,501):
  assert Q(1,2)*(1+Q(3,d)-Q(4,d**3))<=Q(25,27)
 print(count,'weighted-graph ensemble members in exact random-support checks')
if __name__=='__main__':random_test()
