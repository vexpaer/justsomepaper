from fractions import Fraction as F
from itertools import product
from math import lcm,prod
from verify import calc,groups,grouped_bound,check_groups,target,HIGH,high_threshold,high_bound
def mm(X,Y):return [[sum(a*b for a,b in zip(x,y))for y in zip(*Y)]for x in X]
def dot(u,v):return sum(w*a*b for w,a,b in zip([1,3,1],u,v))
def psd(H):
 return all(H[i][i]>=0 for i in range(3)) and all(H[i][i]*H[j][j]>=H[i][j]**2 for i in range(3)for j in range(i)) and H[0][0]*(H[1][1]*H[2][2]-H[1][2]**2)-H[0][1]*(H[0][1]*H[2][2]-H[0][2]*H[1][2])+H[0][2]*(H[0][1]*H[1][2]-H[0][2]*H[1][1])>=0
def spectral_cert(g,lo,hi,L=None):
 Q=[[sum(u[i]*u[j]for u in g)for j in range(3)]for i in range(3)]
 D=[F(1),F(1,3),F(1)]
 assert psd([[Q[i][j]-lo*D[i]*(i==j)for j in range(3)]for i in range(3)])
 assert psd([[hi*D[i]*(i==j)-Q[i][j]for j in range(3)]for i in range(3)])
 if L is not None:assert any(Q[i][i]/D[i]>=L for i in range(3))
def direct_path(C):
 N=len(C);L=lcm(*(x.denominator for row in C for x in row))
 Z=[[int(x*L)for x in row]for row in C]
 dp=[[0]*N for _ in range(1<<N)]
 for i in range(N):dp[1<<i][i]=1
 for mask in range(1,1<<N):
  if mask.bit_count()>=8:continue
  for i in range(N):
   if dp[mask][i]:
    for j in range(N):
     if not(mask>>j&1):dp[mask|1<<j][j]+=dp[mask][i]*Z[i][j]
 return F(sum(sum(dp[m])for m in range(1<<N)if m.bit_count()==8),L**7)
def check(g,N,m,delta,cov=False,shell=None):
 assert len(g)==N and all(dot(u,u)==1 for u in g) and all(sum(u[i]for u in g)==0 for i in range(3))
 G=[[dot(u,v)for v in g]for u in g];C=[[F(0)if i==j else (1+G[i][j])/2 for j in range(N)]for i in range(N)]
 Fc=sum(x*x for row in G for x in row)
 spectral_cert(g,max(0,m-delta),min(N,m+delta),shell)
 if cov:assert Fc<=F(N*N,3)+F(3,2)*delta*delta
 L=lcm(m.denominator,*(x.denominator for row in C for x in row),*(x.denominator for row in G for x in row))
 Z=[[int(x*L)for x in row]for row in C];Zg=[[int(x*L)for x in row]for row in G];V=[[x-(int(m*L) if i==j else 0)for j,x in enumerate(row)]for i,row in enumerate(Zg)]
 mats={0:Z};den={0:L};P=Zg
 for t in range(1,7):
  P=mm(P,V);mats[t]=P;den[t]=4*L**(t+1)
 def E(p,i,j):return F(mats[p][i][j],den[p])
 q=(N-m)/4;beta=m/2-1;alpha=m/2-2
 ids=0
 for i,j in product(range(N),repeat=2):
  assert F(sum(Z[i][k]*Z[k][j]for k in range(N)),L*L)==q+beta*(i==j)+alpha*C[i][j]+E(1,i,j);ids+=1
 for p in range(1,4):
  P=mm(Z,mats[p])
  for i,j in product(range(N),repeat=2):assert F(P[i][j],L*den[p])==beta*E(p,i,j)+E(p+1,i,j)/2;ids+=1
 for p,t in product(range(1,3),repeat=2):
  P=mm(mats[p],mats[t])
  for i,j in product(range(N),repeat=2):assert F(P[i][j],den[p]*den[t])==m/4*E(p+t,i,j)+E(p+t+1,i,j)/4;ids+=1
 A=calc(N,m);Gr=groups(A);check_groups(A,Gr);direct=direct_path(C)
 total=F(0);assign=0
 for (n,E0),w in A.items():
  totalden=prod(den[t]for _,_,t in E0);z=0
  for p in product(range(N),repeat=n):
   z+=prod(mats[t][p[a]][p[b]]for a,b,t in E0)
  total+=w*F(z,totalden);assign+=N**n
 assert direct==total
 B=grouped_bound(N,m,delta,A,Gr,L=shell,covcap=cov)[0]
 assert direct<=B<target(N)
 print('FRAME',N,'F',Fc,'S',direct,'bound',B,'mapped',assign,'identities',ids,flush=True)
 return assign,ids
def pairs(vs):return [tuple(s*x for x in v)for v in vs for s in [-1,1]]
x=(F(1),F(0),F(0));z=(F(0),F(0),F(1));y1=(F(-1,2),F(1,2),F(0));y2=(F(-1,2),F(-1,2),F(0));triangle=[x,y1,y2]
triZ=[z,(F(0),F(1,2),F(-1,2)),(F(0),F(-1,2),F(-1,2))]
def tilt(t):return ((1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t),F(0))
def nearZ(t):return (2*t/(1+t*t),F(0),(1-t*t)/(1+t*t))
def high_audit(g,N):
 assert len(g)==N and all(dot(u,u)==1 for u in g) and all(sum(u[i]for u in g)==0 for i in range(3))
 lam=sum(u[2]**2 for u in g);Z=sum(max(F(0),u[2])for u in g)
 assert lam>=high_threshold(HIGH[N]) and Z>=HIGH[N]
 a=sum(u[2]>=0 for u in g)
 G=[[dot(u,v)for v in g]for u in g];C=[[F(0)if i==j else (1+G[i][j])/2 for j in range(N)]for i in range(N)]
 W=sum(C[i][j]for i in range(N)for j in range(N)if g[i][2]>=0>g[j][2])
 assert W<=(a*(N-a)-Z*Z)/2
 direct=direct_path(C);B=high_bound(N,a,HIGH[N]);assert direct<=B<target(N)
 print('HIGH FRAME',N,'lambda-axis',lam,'Z',Z,'S',direct,'upper',B,flush=True)
if __name__=='__main__':
 cases=[
  (12,pairs([z,z,x,x,y1,y2]),F(4),F(9,5),True,None),
  (13,triangle+pairs([z,z,z,x,x]),F(13,3),F(29,10),True,None),
  (14,pairs([z,z,z,z,x,x,y1]),F(14,3),F(4),True,None),
  (15,triangle+pairs([z,z,z,z,x,x]),F(5),F(5),True,None),
  (16,pairs([z,z,z,z,z,x,x,x]),F(16,3),F(6),True,None),
  (13,triangle+pairs([z,z,tilt(F(1,10)),y1,y2]),F(16,5),F(16,5),False,None),
  (14,pairs([z,z,z,z,x,x,y1]),F(21,5),F(21,5),False,None),
  (15,triangle+pairs([z,z,z,z,z,x]),F(5),F(5),False,None),
  (16,pairs([z,z,z,z,nearZ(F(1,8)),nearZ(F(-1,8)),x,x]),F(59,10),F(59,10),False,F(58,5)),
 ]
 ass=ids=0
 for g in cases:
  N,vs,m,d,cov,L=g;t,u=check(vs,N,m,d,cov,L);ass+=t;ids+=u
 for N in [13,14,15,16]:
  g=triZ+pairs([z]*((N-3)//2)) if N%2 else pairs([z]*(N//2-1)+[nearZ(F(1,20))])
  high_audit(g,N)
 print('PASS',len(cases),'grouped frames',ass,'mapped assignments',ids,'matrix-identity controls; 4 high spectral direct DPs')
