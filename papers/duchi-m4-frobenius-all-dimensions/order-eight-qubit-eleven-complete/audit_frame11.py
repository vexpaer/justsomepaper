from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(1111)
def dot(a,b):
 return a[0]*b[0]+3*a[1]*b[1]+a[2]*b[2] # physical y=√3 * second coordinate
tri=[(F(1),F(0),F(0)),(-F(1,2),F(1,2),F(0)),(-F(1,2),-F(1,2),F(0))]
checks=0
for run in range(24):
 g=tri[:]
 for i in range(4):
  t=F(rng.randint(-7,7),rng.randint(1,7));v=((1-t*t)/(1+t*t),F(0),2*t/(1+t*t))
  g.extend([v,tuple(-x for x in v)])
 assert all(dot(a,a)==1 for a in g) and all(sum(a[i] for a in g)==0 for i in range(3))
 G=[[dot(a,b)for b in g]for a in g];cov=sum(x*x for row in G for x in row)
 C=[[F(0)if i==j else (1+G[i][j])/2 for j in range(11)]for i in range(11)]
 sums=[F(0)]*5
 for omit in combinations(range(11),3):
  rest=[i for i in range(11)if i not in omit];x=sum(G[i][j]for i in omit for j in omit);e=[sum(C[i][j]for j in rest)-3 for i in rest]
  assert sum(e)==x/2
  r=sum(C[i][j]**2 for i,j in combinations(rest,2));t=sum(C[i][j]*C[j][k]*C[k][i]for i in rest for j in rest for k in rest)
  for k,z in enumerate([x,x*x,r,t,sum(y*y for y in e)]):sums[k]+=z
  checks+=1
 a,b,r,t,ee=[z/165 for z in sums]
 assert a==F(12,5) and b==F(367,45)+F(14,165)*(cov-F(121,3))
 assert r==F(56,880)*(77+cov)
 assert t>=F(336,990)*(F(9,2)**3-7+(cov*cov/11-6*cov+108)/8)
 assert ee==(7*(cov-11)+22)/165
print(checks,'independent exact frame subset moment checks PASS')
