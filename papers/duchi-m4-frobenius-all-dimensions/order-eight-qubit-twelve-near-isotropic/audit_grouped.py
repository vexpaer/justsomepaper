from fractions import Fraction as F
from itertools import product
from math import lcm
from reduce_full import calc
from grouped_iso import bound
A=calc()
def mm(X,Y):
 return [[sum(a*b for a,b in zip(x,y))for y in zip(*Y)]for x in X]
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def check(g):
 n=12;assert len(g)==n and all(dot(u,u)==1 for u in g) and all(sum(u[i]for u in g)==0 for i in range(3))
 G=[[dot(u,v)for v in g]for u in g];C=[[F(0)if i==j else (1+G[i][j])/2 for j in range(n)]for i in range(n)]
 L=lcm(*(x.denominator for row in C for x in row),*(x.denominator for row in G for x in row))
 Z=[[int(x*L)for x in row]for row in C];Zg=[[int(x*L)for x in row]for row in G];V=[[x-(4*L if i==j else 0)for j,x in enumerate(row)]for i,row in enumerate(Zg)]
 matrices={0:Z};denom={0:L};P=Zg
 for t in range(1,7):
  P=mm(P,V);matrices[t]=P;denom[t]=4*L**(t+1)
 # check the two spectral reduction identities directly at p,q<=3
 for i,j in product(range(n),repeat=2):assert F(sum(Z[i][k]*Z[k][j]for k in range(n)),L*L)==2+(i==j)+F(matrices[1][i][j],denom[1])
 for p in range(1,4):
  P=mm(Z,matrices[p])
  for i,j in product(range(n),repeat=2):assert F(P[i][j],L*denom[p])==F(matrices[p][i][j],denom[p])+F(matrices[p+1][i][j],2*denom[p+1])
 for p,q in product(range(1,3),repeat=2):
  P=mm(matrices[p],matrices[q])
  for i,j in product(range(n),repeat=2):assert F(P[i][j],denom[p]*denom[q])==F(matrices[p+q][i][j],denom[p+q])+F(matrices[p+q+1][i][j],4*denom[p+q+1])
 dp=[[0]*n for _ in range(1<<n)]
 for i in range(n):dp[1<<i][i]=1
 for mask in range(1,1<<n):
  if mask.bit_count()>=8:continue
  for i in range(n):
   if dp[mask][i]:
    for j in range(n):
     if not(mask>>j&1):dp[mask|1<<j][j]+=dp[mask][i]*Z[i][j]
 direct=F(sum(sum(dp[m])for m in range(1<<n)if m.bit_count()==8),L**7)
 total=F(0);terms=0
 for (n0,E),w in A.items():
  z=0;den=1
  for a,b,t in E:den*=denom[t]
  for labels in product(range(n),repeat=n0):
   q=1
   for a,b,t in E:q*=matrices[t][labels[a]][labels[b]]
   z+=q
  total+=w*F(z,den);terms+=n**n0
 assert direct==total,(direct,total)
 Fc=sum(x*x for row in G for x in row)
 if Fc<=F(41667,800):assert direct<=bound(F(33,20))[2]<155925
 print('F=',Fc,'direct=',direct,'mapped core assignments',terms)
axes=[[F(i==k)for i in range(3)]for k in range(3)]
def paired(vs):return [tuple(s*x for x in v)for v in vs for s in [-1,1]]
for t in [F(0),F(1,20),F(1,10),F(1,5),F(1,2),F(1)]:
 u=[(1-t*t)/(1+t*t),2*t/(1+t*t),F(0)]
 check(paired(axes+axes[1:]+[u]))
z=bound(F(33,20))[2]
assert z<F(155925);print('maximum exact bound at F<=41667/800:',z,float(z))
