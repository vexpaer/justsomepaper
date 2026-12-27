from fractions import Fraction as F
from itertools import product
from grouped_iso import bound
from reduce_full import calc
from collections import Counter
from math import comb
A=calc()
# Group exact E1 polynomial coefficients, normalized under endpoint exchange
G=Counter();P=Counter();L=Counter()
for (n,E),w in A.items():
 es=[e for e in E if e[2]]
 if len(es)!=1 or es[0][2]!=1:continue
 a,b,_=es[0];C=Counter((x,y)for x,y,t in E if not t)
 if n==2 and a!=b:P[len(E)-1]+=w
 elif n==2 and a==b:L[len(E)-1]+=w
 elif n==3:
  if a==b:
   b,c=[i for i in range(3)if i!=a]
   G[True,*sorted([C[tuple(sorted((a,b)))],C[tuple(sorted((a,c)))]]),C[tuple(sorted((b,c)))]]+=w
  else:
   c=3-a-b;G[False,C[tuple(sorted((a,b)))],*sorted([C[tuple(sorted((a,c)))],C[tuple(sorted((b,c)))]])]+=w
assert P=={2:-943,3:-191,4:220,5:-76}
assert L=={3:-72,4:310,5:-72}
assert G=={(False,2,1,2):72,(False,1,2,2):52,(False,1,1,3):48,(False,2,0,3):24,(False,0,2,3):24,(False,0,2,2):-44,(False,1,1,2):-176,(True,1,2,2):32,(True,2,2,1):16,(True,1,1,3):13,(True,0,2,3):8,(True,0,1,4):4,(True,0,0,3):-4,(True,0,1,3):-22,(True,1,1,2):-33}
k=[sum(F(v*comb(d,j),2**d)for d,v in P.items()if j<=d)for j in range(6)]
assert k==[F(-993,4),F(-500),F(-1989,8),F(59,8),F(15,8),F(-19,8)]
mesh=[F(i,20)for i in range(21)];checks=0
for x in mesh:
 assert -1390+660*x-24*x*x-120*x**3+36*x**4<=-838
 assert -6<=-72*x+310*x*x-72*x**3<=166
 assert 40*x*x-36*x**3<=F(16000,2187)
 checks+=3
 for y,z in product(mesh,repeat=2):
  p=24*(x*y+x*z+y*z)+40*sum(a*b*b for i,a in enumerate((x,y,z))for j,b in enumerate((x,y,z))if i!=j)-F(28,3)*sum(a*b**3 for i,a in enumerate((x,y,z))for j,b in enumerate((x,y,z))if i!=j)-F(68,3)*(x*x*y*y+x*x*z*z+y*y*z*z)+80*x*y*z-F(56,3)*x*y*z*(x+y+z)
  assert p<=212
  for m,cap in [(x*y*y*z*(-176+72*x+48*y+52*z),128*x*y*z),(y*y*z*z*(24*y-44),44*y*y*z*z),(x*y*z*z*(32*x-33),9*y*z*z),(x*z**3*(8*x-22+4*z),22*x*z**3)]:
   assert -cap<=m<=0
  checks+=5
z=bound(F(33,20))[2];assert z==F(33037037698627711,212336640000)<155925
print(checks,'exact mesh checks; symbolic group and exact cap PASS:',z)
from reduce import calc as plain_calc, key as plain_key
plain,_=plain_calc()
assert {plain_key(n,[(a,b)for a,b,t in E]):w for (n,E),w in A.items() if all(t==0 for a,b,t in E)}=={k:v for k,v in plain.items()if v}
assert len(A)==106 and sum(1 for (n,E) in A if not any(t for a,b,t in E))==19
print("106 exact colored normal forms, 19 uncolored, all coefficients cross-checked")
