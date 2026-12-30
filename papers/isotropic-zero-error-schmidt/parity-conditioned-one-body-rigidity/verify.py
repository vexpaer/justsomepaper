from itertools import combinations
from fractions import Fraction as F
from collections import Counter
W=[i.bit_count() for i in range(16)]
M=[tuple((-1)**((i>>j)&1) for j in range(4)) for i in range(16)]
E=[i for i in range(16) if W[i]%2==0];O=[i for i in range(16) if W[i]%2]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def vecs(S,k):return [(q,i) for q in combinations(S,k) for i in S if i not in q]
def coeff(e,o,ke,ko,inter):
 qe,ie=e;qo,io=o
 # We parameterize t globally: fraction even=(5+t)/2-ke and odd=(5-t)/2-ko
 v0=tuple(sum(M[i][j] for i in qe+qo)+F(5-2*ke,2)*M[ie][j]+F(5-2*ko,2)*M[io][j] for j in range(4))
 v1=tuple(F(M[ie][j]-M[io][j],2) for j in range(4))
 return (dot(v0,v0),2*dot(v0,v1),dot(v1,v1)),v0,v1
def nonneg(q,l,r):
 a,b,c=q
 vals=[a+b*l+c*l*l,a+b*r+c*r*r]
 if c>0 and l<-b/(2*c)<r:
  vals.append(a-b*b/(4*c))
 return min(vals)>=0
tot=0;classes=Counter()
for lo,hi,ke,ko,target in [(0,1,2,2,(35,0,1)),(1,3,3,1,(45,-12,3)),(3,5,4,0,(117,-36,3))]:
 for e in vecs(E,ke):
  for o in vecs(O,ko):
   c,v0,v1=coeff(e,o,ke,ko,lo);classes[(lo,c)]+=1
   d=tuple(F(y)-x for x,y in zip(c,target))
   assert nonneg(d,F(lo),F(hi)),(lo,c,d)
   tot+=1
   if lo!=0:continue
   if c!=tuple(map(F,target)):
    q=(d[0]-2,d[1],d[2]+2)
    assert nonneg(q,F(0),F(1)),(c,q)
    tot+=1
    continue
   qe,ie=e;qo,io=o;s=ie^io
   assert W[s]==1
   p0={i:1 if i in qe+qo else 0 for i in range(16) if i not in [ie,io]}
   assert all(p0[i]==p0[i^s] for i in p0)
   for S,q,f in [(E,qe,ie),(O,qo,io)]:
    for i in S:
     if i==f:continue
     sign=1 if i in q else -1; d0=sign*dot(v0,tuple(x-y for x,y in zip(M[i],M[f])));d1=sign*dot(v1,tuple(x-y for x,y in zip(M[i],M[f])))
     assert d0>=2 and d0+d1>=0,(e,o,i,d0,d1)
     tot+=2
   tot+=2
 print('interval',lo,hi,'max vertices',classes[(lo,tuple(map(F,target)))])
print('exact assertion count',tot,'polynomial classes',len(classes))
# explicit equality witnesses for each interval
for t,ke,ko,target,e,o in [(F(1,3),2,2,(35,0,1),((0,3),5),((1,2),4)),(F(5,3),3,1,(45,-12,3),((0,3,5),9),((1,),2)),(F(10,3),4,0,(117,-36,3),((0,3,5,9),6),((),1))]:
 q,_,_=coeff(e,o,ke,ko,0);assert q==tuple(map(F,target))
# Rational envelope and final witness comparisons.
k=F(97,200)
assert 4*k-2+k*k/4<0
assert (4-2*k)/3==F(101,100)
assert (1+4*k)/3==F(49,50)
assert F(103,3)+F(101,100)+F(49,50)>36
a,b,g=100,131,514
K=F(4*g*(a+b),a+b+g)
assert 0<a<=b and a+b<=g<=3*(a+b) and K<=F(4*(a+b)*(2*a-b),a)
U=max(37*a-3*b-K,36*a-4*b-g)
V=F(103*a,3)+F(101*a,100)**2/(4*(g-F(49*a,50)))
assert U==F(1988779,745) and V==F(17169803,4992)
l=F(74767439,10**8);h=F(74767440,10**8)
assert (2*l)**4<5<(2*h)**4
tar=100*80*4*l**3*(1-h)-131*80*4*h*(1-l)**3-514*80*(1-l)**4
assert tar>F(2704599,1000)
assert tar>U+(V-U)/22
print('exact scalar witness checks PASS', 'outside weight >1/22')
# Independent rational projections, assembled from disjoint rank-one pairs with
# Hamming distance >=2 and singleton occupied coordinates. All one-site
# transverse Pauli traces are exactly zero.
import random
rng=random.Random(20261230)
for rep in range(1500):
 rem=list(range(16));rng.shuffle(rem);diag=[F(0)]*16
 # disjoint support yields exact orthogonal rank-five projection
 for j in range(5):
  i=rem.pop()
  opts=[x for x in rem if W[x^i]>=2]
  if opts and rng.randrange(4):
   z=rng.choice(opts);rem.remove(z)
   r=F(rng.randint(1,15),rng.randint(1,15));a0=(1-r*r)/(1+r*r);b0=2*r/(1+r*r)
   assert a0*a0+b0*b0==1
   diag[i]=a0*a0;diag[z]=b0*b0
  else:diag[i]=1
 assert sum(diag)==5
 m=tuple(sum(diag[i]*M[i][j] for i in range(16)) for j in range(4))
 A=dot(m,m);t=abs(sum((-1)**W[i]*diag[i] for i in range(16)))
 if t<=1:assert A<=35+t*t-F(2,3)*(1-t)**2*(1+k*t)
 assert A<= F(103,3)+F(101,100)*t+F(49,50)*t*t
print('1500 independent aligned rational projector checks PASS')
