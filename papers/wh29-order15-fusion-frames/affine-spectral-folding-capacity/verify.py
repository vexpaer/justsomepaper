from fractions import Fraction as Q
from itertools import product
from math import gcd,prod
from collections import Counter
# exact matrix multiplication, affine permutations and orbit-length distribution.
def mul(A,B,m):a,b,c,d=A;e,f,g,h=B;return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
def affine(F,w,m):
 a,b,c,d=F;i,j=w
 return tuple(((a*x+b*y+i)%m)*m+(c*x+d*y+j)%m for x,y in product(range(m),repeat=2))
def cycles(P):
 seen=set();H=Counter()
 for i in range(len(P)):
  if i in seen:continue
  j=i;n=0
  while j not in seen:seen.add(j);n+=1;j=P[j]
  assert i==j;H[n]+=1
 return H
from math import lcm
def matorder(F,m):
 G=(1,0,0,1);k=0
 while True:
  G=mul(G,F,m);k+=1
  if G==(1,0,0,1):return k
A=0;B=0;C=0
for m in (3,5,7,9):
 for F in product(range(m),repeat=4):
  if (F[0]*F[3]-F[1]*F[2])%m!=1:continue
  linear_order=matorder(F,m)
  for w in product(range(m),repeat=2):
   H=cycles(affine(F,w,m));L=lcm(*H.keys());q=min(H)
   assert all(d%q==0 for d in H) and L%linear_order==0
   # independent fixed-point count of every power by cycle lengths, verify exact q-fold
   fix=lambda t:sum(d*n for d,n in H.items() if t%d==0)
   for t in range(L):
    assert (fix(t)>0)==(t%q==0)
    B+=1
   if q>1:C+=1
   A+=1
print('Affine local complete census:',A,'elements;',B,'trace-support checks;',C,'nonfixed elements (q>1)')
# verify exact phase capacity and closed max/min for all semisimple balanced multiplicities
cases=checks=gains=0; examples=[]
for p in (3,5,7,11,13,17,19):
 for r in range(1,4):
  L=p**r;root=Counter((i*i)%L for i in range(L));z=L-len(root)
  for e in range(r,r+4):
   M=p**e
   a=[root[j]*p**(e-r) for j in range(L)]
   assert sum(a)==M
   for N in range(max(3,L-1),min(30000,30*L)+1):
    if N%2==0 or gcd(M,N)!=1:continue
    if N%L==1:sig=1
    elif N%L==L-1:sig=-1
    else:continue
    c=(N-sig)//L
    S=sum(min(x,c) for x in a)
    # all phase shifts via special sector index
    vals=[S+min(x,c+sig)-min(x,c) for x in a]
    expect=S+(int(max(a)>c) if sig==1 else 0)
    assert max(vals)==expect
    assert min(vals)==S-(int(max(a)>=c) if sig==-1 else 0)
    # full exact capacity vs previous empty-only bound; no need M>=N.
    threshold=M*N+1
    empty=z*c-(sig==-1)
    if expect*(M+N)<threshold and (N-empty)*(M+N)>=threshold:
     gains+=1
     if len(examples)<12:examples.append((p,e,r,N,sig,expect, N-empty))
    checks+=len(vals);cases+=1
print('Balanced complement:',cases,'dimension/order cases;',checks,'phase capacities; stronger exclusions',gains)
print('examples',examples)
