from fractions import Fraction as F
from itertools import product
from math import lcm,prod
from general_colored import calc,bound
def mm(X,Y):return [[sum(a*b for a,b in zip(x,y))for y in zip(*Y)]for x in X]
def dot(u,v):return sum(w*a*b for w,a,b in zip([1,3,1],u,v))
def check(g,N,delta):
 assert len(g)==N and all(dot(u,u)==1 for u in g) and all(sum(u[i]for u in g)==0 for i in range(3))
 G=[[dot(u,v)for v in g]for u in g];C=[[F(0)if i==j else (1+G[i][j])/2 for j in range(N)]for i in range(N)]
 L=lcm(3,*(x.denominator for row in C for x in row),*(x.denominator for row in G for x in row))
 Z=[[int(x*L)for x in row]for row in C];Zg=[[int(x*L)for x in row]for row in G];V=[[x-(N*L//3 if i==j else 0)for j,x in enumerate(row)]for i,row in enumerate(Zg)]
 mats={0:Z};den={0:L};P=Zg
 for t in range(1,7):
  P=mm(P,V);mats[t]=P;den[t]=4*L**(t+1)
 def E(p,i,j):return F(mats[p][i][j],den[p])
 q=F(N,6);beta=q-1;alpha=q-2
 ids=0
 for i,j in product(range(N),repeat=2):
  assert F(sum(Z[i][k]*Z[k][j]for k in range(N)),L*L)==q+beta*(i==j)+alpha*C[i][j]+E(1,i,j);ids+=1
 for p in range(1,4):
  P=mm(Z,mats[p])
  for i,j in product(range(N),repeat=2):assert F(P[i][j],L*den[p])==beta*E(p,i,j)+E(p+1,i,j)/2;ids+=1
 for p,t in product(range(1,3),repeat=2):
  P=mm(mats[p],mats[t])
  for i,j in product(range(N),repeat=2):assert F(P[i][j],den[p]*den[t])==F(N,12)*E(p+t,i,j)+E(p+t+1,i,j)/4;ids+=1
 dp=[[0]*N for _ in range(1<<N)]
 for i in range(N):dp[1<<i][i]=1
 for mask in range(1,1<<N):
  if mask.bit_count()>=8:continue
  for i in range(N):
   if dp[mask][i]:
    for j in range(N):
     if not(mask>>j&1):dp[mask|1<<j][j]+=dp[mask][i]*Z[i][j]
 direct=F(sum(sum(dp[m])for m in range(1<<N)if m.bit_count()==8),L**7)
 A=calc(N);total=F(0);assign=0
 for (n,E0),w in A.items():
  totalden=prod(den[t]for _,_,t in E0);z=0
  for p in product(range(N),repeat=n):
   z+=prod(mats[t][p[a]][p[b]]for a,b,t in E0)
  total+=w*F(z,totalden);assign+=N**n
 assert direct==total
 Fc=sum(x*x for row in G for x in row)
 if Fc<=F(N*N,3)+F(3,2)*delta*delta:assert direct<=bound(N,delta,A)[2]<F(prod(range(N-7,N+1)),128)
 return Fc,direct,assign,ids
def pairs(vs):return [tuple(s*x for x in v)for v in vs for s in [-1,1]]
x=(F(1),F(0),F(0));z=(F(0),F(0),F(1));y1=(F(-1,2),F(1,2),F(0));y2=(F(-1,2),F(-1,2),F(0));triangle=[x,y1,y2]
def tilt(t):return ((1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t),F(0))
for N,delta in [(13,F(27,20)),(14,F(11,5)),(15,F(3)),(16,F(37,10))]:
 A=calc(N);B=bound(N,delta,A)[2];target=F(prod(range(N-7,N+1)),128)
 assert B<target
 print('theorem',N,'forms',len(A),'cutoff',F(N*N,3)+F(3,2)*delta**2,'bound',B,'target',target)
 for t in [F(0),F(1,10)]:
  if N==13:g=triangle+pairs([z,z,tilt(t),y1,y2])
  elif N==14:g=pairs([z,z,tilt(t),x,y1,y1,y2])
  elif N==15:g=triangle+pairs([z,z,z,tilt(t),y1,y2])
  else:g=pairs([z,z,z,tilt(t),x,y1,y1,y2])
  fc,S,m,ids=check(g,N,delta)
  print('audit',N,'F',fc,'S',S,'mapped assignments',m,'identities',ids)
