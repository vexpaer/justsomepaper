from itertools import combinations,product
from random import Random
rng=Random(20261231)
checks=0
def ck(x):
 global checks
 assert x;checks+=1
def k(n):return [[int(i<j)-int(i>j) for j in range(n)] for i in range(n)]
def test(T,d):
 n=len(T);K=k(n)
 ck(sum(d)==0 and all(sum(T[i][j]*d[j] for j in range(n))==1 for i in range(n)))
 back=[(i,j) for i,j in combinations(range(n),2) if T[i][j]==-1]
 B=sum(j-i for i,j in back)
 p=[0]+[sum(d[:i]) for i in range(1,n+1)]
 for i in range(1,n):
  ck(p[i]*(p[i]+1)==-2*sum(d[a]*d[b] for a,b in back if a<i<=b))
  ck(0<=p[i]*(p[i]+1)<=2*sum(a<i<=b for a,b in back))
 pi=[2*sum(x==1 for x in d[:i+1])-1 if d[i]==1 else 2*sum(x==-1 for x in d[:i+1])-2 for i in range(n)]
 ck(sorted(pi)==list(range(n)))
 dx=[pi[i]-i for i in range(n)]
 ck(sum(x*x for x in dx)==sum(v*(v+1) for v in p))
 ck(sum(x*x for x in dx)<=2*B)
 inv=[(i,j) for i,j in combinations(range(n),2) if pi[i]>pi[j]]
 ck(sum(j-i for i,j in inv)==sum(pi[i]-pi[j] for i,j in inv)==sum(x*x for x in dx)//2)
 # reference ordered comparison
 T1=[[0]*n for _ in range(n)]
 for i,j in product(range(n),repeat=2):T1[pi[i]][pi[j]]=T[i][j]
 dp=[0]*n
 for i in range(n):dp[pi[i]]=d[i]
 ck(dp==[(-1)**(i+1) for i in range(n)])
 changed=[(i,j) for i,j in combinations(range(n),2) if T1[i][j]!=K[i][j]]
 L=sum(j-i for i,j in changed)
 ck(L<=6*B)
 deg=[sum(i in pair for pair in changed) for i in range(n)]
 ck(sum(x*x for x in deg)<=8*L)
 ck(all(sum((T1[i][j]-K[i][j])*dp[j] for j in range(n))==0 for i in range(n)))
for n in [4,6]:
 for signs in product([-1,1],repeat=n*(n-1)//2):
  S=[[0]*n for _ in range(n)]
  for (i,j),v in zip(combinations(range(n),2),signs):S[i][j]=v;S[j][i]=-v
  d=[sum(r) for r in S]
  if not all(abs(v)==1 for v in d):continue
  T=[[d[i]*S[i][j]*d[j] for j in range(n)]for i in range(n)]
  test(T,d)
for n in [8,10,16,32,64]:
 for _ in range(80):
  d=[(-1)**(i+1) for i in range(n)];K=k(n);S=[[d[i]*K[i][j]*d[j] for j in range(n)]for i in range(n)]
  for k_ in range(20):
   i,j,l=rng.sample(range(n),3)
   if S[i][j]==S[j][l]==S[l][i]:
    for a,b in [(i,j),(j,l),(l,i)]:S[a][b]*=-1;S[b][a]*=-1
  perm=list(range(n));rng.shuffle(perm);d=[d[i] for i in perm];S=[[S[i][j] for j in perm]for i in perm]
  T=[[d[i]*S[i][j]*d[j] for j in range(n)]for i in range(n)]
  test(T,d)
print('PASS exact cut identities, squared stable displacement and weighted transfer:',checks)
