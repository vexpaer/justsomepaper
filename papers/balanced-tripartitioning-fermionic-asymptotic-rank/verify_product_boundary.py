#!/usr/bin/env python3
"""Directed rational certificates for all six boundary faces."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

O=("420","411","330","321","222")
N=(6,3,3,6,1)
A=tuple(tuple(F(x.count(str(i)),3) for i in range(5)) for x in O)
pairs=list(product((0,3),(1,2,4)))

def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,x):return (a[0]*x,a[1]*x) if x>=0 else (a[1]*x,a[0]*x)
def sig(xs):
    s=(F(0),F(0))
    for a in xs:s=add(s,a)
    return s

def ln_between_1_and_2(x):
    assert 1<=x<=2
    y=(x-1)/(x+1)
    l=2*sum((y**(2*j+1)/F(2*j+1) for j in range(19)),F(0))
    return l,l+2*y**39/(39*(1-y*y))

L2=ln_between_1_and_2(F(2))

@lru_cache(None)
def lg(x):
    if x<1:return scale(lg(1/x),F(-1))
    k=0
    while x>=2:k+=1;x/=2
    l,u=ln_between_1_and_2(x)
    return k+l/L2[1],k+u/L2[0]

l3=lg(F(3))
GG=(scale(lg(F(15)),F(2)),scale(add(scale(l3,F(12)),(F(4),F(4))),F(1,5)),
    scale(lg(F(20)),F(2)),scale(add(scale(l3,F(13)),(F(6),F(6))),F(1,5)),
    scale(add(scale(l3,F(12)),(F(8),F(8))),F(1,5)))

def mean(q,z=range(5)):
    return tuple(sum(q[j]*A[i][v] for j,i in enumerate(z)) for v in range(5))
def cross(v,b):
    return sig(scale(lg(bb),-vv) for vv,bb in zip(v,b) if vv)

def product_q(w):
    x=[N[i]*w[int(k[0])]*w[int(k[1])]*w[int(k[2])] for i,k in enumerate(O)]
    return tuple(z/sum(x) for z in x)

w0=tuple(map(F,("12","3",".843","1","1")))
w1=tuple(map(F,("49","5.6",".786","1","1")))
T=(F(0),F(1,12),F(1,8))
B=(
 ((35897,54612,9491),(35897,54612,9491),(33333,33334,33333),
  (60920,34034,5046),(60920,34034,5046),(43844,28078,28078)),
 ((45007,43885,11108),(33994,56677,9329),(30716,40977,28307),
  (64876,34976,148),(72537,27463,0),(46679,22737,30584)),
 ((49456,38844,11700),(33051,57704,9245),(29323,44835,25842),
  (64228,35772,0),(75219,24781,0),(47847,20340,31813)),
 )
done=0
for jj,w in enumerate((w0,w1)):
 q=product_q(w); m=mean(q)
 for e in (jj,jj+1):
  t=T[e]; low=add(cross(m,m),scale(sig(scale(g,z) for g,z in zip(GG,q)),t))[0]
  ups=[]
  for removed,b in zip(pairs,B[e]):
   assert sum(b)==100000
   z=[i for i in range(5) if i not in removed]
   ref=mean([F(x,100000) for x in b],z)
   assert all(all(not a or bb>0 for a,bb in zip(A[i],ref)) for i in z)
   ups += [add(cross(A[i],ref),scale(GG[i],t))[1] for i in z]
   done+=3
  gap=low-max(ups)
  assert gap>F(1,2000),float(gap)
  print("interval",jj,"endpoint",str(t),"certified gap >",gap.numerator*10**8//gap.denominator,"e-8")
assert done==72
