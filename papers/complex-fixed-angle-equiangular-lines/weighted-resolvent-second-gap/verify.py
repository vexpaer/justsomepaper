from fractions import Fraction as F
from itertools import combinations,product
from random import Random
rng=Random(20261231)
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def solve(t,w,lam):
 n=len(w);A=[[F(i==j)-lam*t[i][j]*w[j] for j in range(n)]+[F(1)] for i in range(n)]
 for j in range(n):
  k=next(i for i in range(j,n) if A[i][j]);A[j],A[k]=A[k],A[j];x=A[j][j];A[j]=[v/x for v in A[j]]
  for i in range(n):
   if i!=j:
    x=A[i][j]
    if x:A[i]=[a-x*b for a,b in zip(A[i],A[j])]
 z=[r[-1] for r in A];q=sum(w[i]*z[i] for i in range(n))
 ck(all(v>0 for v in z));ck(sum(w[i]*z[i]**2 for i in range(n))==q)
 return q,z
def matrix(n,s):
 T=[[F(0) for _ in range(n)]for _ in range(n)]
 for (i,j),v in zip(combinations(range(n),2),s):T[i][j]=v;T[j][i]=-v
 return T
def qstar(w,lam):
 r=F(1)
 for wi in w:r*=(1-lam*wi)/(1+lam*wi)
 return (1-r)/(lam*(1+r))
def cyclecount(T):
 n=len(T);return sum(T[i][j]==T[j][k]==T[k][i] and abs(T[i][j])==1 for i,j,k in combinations(range(n),3))
def check_uniform(T,eta):
 n=len(T);w=[F(1,n)]*n;lam=n*eta;q,z=solve(T,w,lam);qs=qstar(w,lam)
 ck(q>=qs)
 cyc=cyclecount(T)
 ck((q==qs)==(cyc==0))
 if cyc:
  qt=qstar([F(3,n)]+[F(1,n)]*(n-3),lam)
  ck(q>=qt)
  ck((q==qt)==(cyc==1))
 if lam*q<1:
  ix=sorted(range(n),key=lambda i:z[i],reverse=True)
  W=sum((1-T[ix[i]][ix[j]])*(j-i) for i,j in combinations(range(n),2))
  ck(q-qs>=F(2,n)*eta**2*(1-lam*q)**4/(1+lam*q)**2*W)
 return cyc
for n in (3,4,5):
 for signs in product((-1,1),repeat=n*(n-1)//2):
  T=matrix(n,signs)
  for eta in (F(1,n),F(1,n+1)):check_uniform(T,eta)
print('uniform exhaustive 3..5 two scales checks',checks)
for n in range(6,13):
 for k in range(90):
  T=matrix(n,[rng.choice((-1,1)) for _ in range(n*(n-1)//2)])
  check_uniform(T,F(1,n))
print('random sign checks',checks)
for n in range(2,11):
 for k in range(75):
  w=[rng.randrange(1,21) for _ in range(n)];w=[F(i,sum(w)) for i in w]
  lam=F(rng.randrange(20,100),100)/(1-min(w))
  T=matrix(n,[F(rng.randrange(-4,5),4) for _ in range(n*(n-1)//2)])
  q,z=solve(T,w,lam);qs=qstar(w,lam);ck(q>=qs)
  # direct transitive equality for arbitrary weight permutations
  K=matrix(n,[F(1)]*(n*(n-1)//2));v=w.copy();rng.shuffle(v);ck(solve(K,v,lam)[0]==qs)
print('weighted box checks',checks)
# exact prefix transport identities, near-regular switching and triangle exclusions
for n in range(2,15,2):
 for plus in combinations(range(n),n//2):
  d=[1 if i in plus else -1 for i in range(n)];ds=[(-1)**(i+1) for i in range(n)]
  e=[0]+[sum(d[:i])-sum(ds[:i]) for i in range(1,n+1)]
  l=sum(abs(e[i]+e[i+1]) for i in range(n));ck(l==2*sum(abs(x) for x in e));ck(l%4==0)
print('prefix exact checks',checks)
for n in (4,6):
 total=0;cl={}
 for signs in product((-1,1),repeat=n*(n-1)//2):
  S=matrix(n,signs);d=[sum(r) for r in S]
  if any(abs(v)!=1 for v in d):continue
  T=[[d[i]*S[i][j]*d[j] for j in range(n)] for i in range(n)]
  ck(all(sum(T[i][j]*d[j] for j in range(n))==1 for i in range(n)));cyc=cyclecount(T);ck(cyc not in (1,2));cl[cyc]=cl.get(cyc,0)+1;total+=1
 print('near regular n',n,'total',total,'cycle histogram',cl)
print('PASS',checks,'exact rational and integer checks')
