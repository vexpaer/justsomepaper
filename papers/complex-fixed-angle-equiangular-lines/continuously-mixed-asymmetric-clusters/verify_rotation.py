# Exact independent rational tests of the skew-axis matching identity.
from fractions import Fraction as F
from random import Random
r=Random(6581);checks=0
I=[[F(i==j) for j in range(3)] for i in range(3)]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(c,A):return [[c*x for x in a] for a in A]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def outer(a,b):return [[x*y for y in b] for x in a]
def cross(a,b):return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def skew(v):return [[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]]
def axis():
 a=F(r.randint(-10,10),r.randint(1,10));b=F(r.randint(-10,10),r.randint(1,10));d=1+a*a+b*b
 return [2*a/d,2*b/d,(1-a*a-b*b)/d]
def check(A,B):
 global checks
 for a,b in zip(A,B):
  for x,y in zip(a,b):assert x==y;checks+=1
for i in range(500):
 a,b=axis(),axis()
 if 1+dot(a,b)==0:continue
 W=skew(cross(b,a));Q=add(add(I,W),sc(1/(1+dot(a,b)),mm(W,W)))
 K=sc(F(-3,5),skew(a));L=sc(F(-3,5),skew(b));P=outer(a,a);S=add(sc(F(4,5),add(I,sc(-1,P))),sc(-1,P))
 check(mm(Q,tr(Q)),I);check(mm(Q,[[x] for x in b]),[[x] for x in a]);check(mm(mm(Q,L),tr(Q)),K)
 check(mm(S,K),mm(K,S));check(mm(S,S),add(I,mm(K,K)))
 T=mm(S,Q);check(mm(T,tr(T)),add(I,mm(K,K)));check(mm(T,L),mm(K,T))
print('exact rational rotation identities',checks)
