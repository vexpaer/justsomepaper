"""Exact reproducibility: rational arithmetic, no floating solver."""
from fractions import Fraction as F
from itertools import product,combinations,permutations
from pathlib import Path
import json
checks=0
def check(x):
 global checks
 assert x
 checks+=1
def mat(n,j):return [[sum(CO[z.bit_count()+j]*(-1)**((z&(i^k)).bit_count()) for z in range(1<<n)) for k in range(1<<n)] for i in range(1<<n)]
CO=(0,479,342,-14,-808);H=[mat(2,j) for j in range(3)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mm(A,B):return [[dot(row,col) for col in zip(*B)] for row in A]
def tr(A):return list(map(list,zip(*A)))
def mv(A,v):return [dot(row,v) for row in A]
def sq(A):return sum(dot(row,row) for row in A)
def diag(*v):return [[x if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
# Explicit determinant minors (independent of cyclic conventions).
def cof(T):
 return [[(-1)**(i+j)*(T[p][s]*T[q][t]-T[p][t]*T[q][s]) for j in range(3) for s,t in [[k for k in range(3) if k!=j]]]for i in range(3) for p,q in [[k for k in range(3) if k!=i]]]
def rat(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
angles=[F(0),F(1,9),F(1,4),F(1,3),F(1,2),F(2,3),F(1)]
def rot(t,axis):
 c,s=rat(t);R=diag(1,1,1);i,j=[k for k in range(3) if k!=axis];R[i][i]=R[j][j]=c;R[i][j]=-s;R[j][i]=s;return R
R=[rot(t,k) for t in [F(0),F(1,4),F(1,2),F(1),F(-1,3)] for k in (0,1,2)]
pure=[]
for t in angles:
 c,d=rat(t);r=c*c-d*d;v=(0,0,r);s=2*c*d
 for i,L in enumerate(R):
  for j,N in enumerate(R):
   if (i+2*j)%3:continue
   S=mm(mm(L,diag(s,-s,1)),tr(N));u=mv(L,v);w=mv(N,v)
   check(dot(u,u)==dot(w,w)==r*r)
   check(sq(S)==3-2*r*r)
   check(mm(S,tr(S))==[[int(k==l)*(1-r*r)+u[k]*u[l] for l in range(3)] for k in range(3)])
   check(mm(tr(S),S)==[[int(k==l)*(1-r*r)+w[k]*w[l] for l in range(3)] for k in range(3)])
   pure.append((u,w,S,r*r))
for t,t2 in product(angles,repeat=2):
 u,s=rat(t);v,q=rat(t2)
 a=(F(0),F(0),(u+v)/2);b=(F(0),F(0),(u-v)/2);T=diag((q+s)/2,(q-s)/2,0)
 check(dot(a,a)+dot(b,b)+sq(T)==1)
 check(mv(T,b)==mv(tr(T),a)==[0]*3)
 check(cof(T)==[[x*y for y in b] for x in a])
 check(abs(a[2])+abs(b[2])<=1)
 bp=4*(dot(a,a)+dot(b,b))
 for U,V,S,rr in pure:
  x=2*(dot(a,U)+dot(b,V));y=2*sum(dot(row,col) for row,col in zip(T,S));bq=2*rr
  check(y*y<=(4-bp)*(2-bq/2-x*x/4))
  k,l=F(9,10),F(3,10)
  for sign in [1,-1]:
   check(2*k*y*sign+k*k*bp+2*l*x*sign+bq/2<=2+4*k*k+4*l*l)
print("joint constraint rational checks:",checks)

def positive(A):
 A=[list(map(F,row)) for row in A]
 for k in range(len(A)):
  pivot=A[k][k];check(pivot>0)
  for i in range(k+1,len(A)):
   for j in range(k+1,len(A)):A[i][j]-=A[i][k]*A[k][j]/pivot
def base(a):return sum(a[i]*H[0][i][j]*a[j] for i,j in product(range(4),repeat=2))
def prior_cert(data):
 a=data["a"];idx=[i for i in range(4) if 0<a[i]<4];r=[a[i] for i in idx];d=len(r)
 y=data["y"];z=data["z"];p=data["tp"];m=data["tm"];check(min(z+p+m)>=0)
 T=[[0]*d for _ in range(d)];extra=0
 for (i,j),v,w in zip(combinations(range(d),2),p,m):
  T[i][j]=T[j][i]=v-w
  extra+=v*(4*min(r[i],r[j])-r[i]*r[j])-w*(4*max(0,r[i]+r[j]-4)-r[i]*r[j])
 for q in [0,1]:
  M=[[2*int(i==j)*(y[i]+(1-q)*z[i])+T[i][j]-2000*H[q+1][idx[i]][idx[j]] for j in range(d)] for i in range(d)]
  positive(M)
 return base(a)+F(sum(y[i]*(4*r[i]-r[i]**2)+z[i]*(4 if r[i]==2 else 2) for i in range(d))+extra,1000)
old=json.loads((Path(__file__).parent/"prior-cq2dual.json").read_text())
maps=[[sum(((x>>i)&1)<<p[i] for i in range(2))^flip for x in range(4)] for p in permutations(range(2)) for flip in range(4)]
allp=[a for a in product(range(5),repeat=4) if sum(a)==5]
canon=lambda a:min(tuple(a[i] for i in m) for m in maps)
orbits={canon(a) for a in allp}
check(len(orbits)==9)
oldbounds=[]
for d in old:
 if d["a"]==[0,1,2,2]:continue
 b=prior_cert(d);check(b<=F(21430873,1000));oldbounds.append(b)
check({tuple(d['a']) for d in old}|{canon((2,1,1,1))}==orbits)
print("seven reused orbit bounds, max:",max(oldbounds))
def newcert(a,Y,Z,overlap,joint):
 active=[i for i in range(4) if 0<a[i]<4]
 h=[4*x-x*x for x in a];U=[(0,2,4,2,0)[x] for x in a]
 M=[[[F(-H[q+1][i][j]) for j in range(4)] for i in range(4)] for q in range(2)]
 def add(q,i,j,v):
  if i==j:M[q][i][j]+=v
  else:M[q][i][j]+=F(v,2);M[q][j][i]+=F(v,2)
 val=base(a)+dot(Y,h)+dot(Z,U)
 check(min(Z)>=0)
 for i in range(4):
  add(0,i,i,Y[i]+Z[i]);add(1,i,i,Y[i])
 for i,j,p in overlap:
  check(p>=0)
  for q in range(2):add(q,i,j,p)
  val+=p*(4*min(a[i],a[j])-a[i]*a[j])
 for i,j,k,l,m in joint:
  check(a[i]==2 and a[j] in (1,3) and m>=0)
  add(1,i,j,2*k*m);add(0,i,i,k*k*m);add(0,i,j,2*l*m);add(0,j,j,F(m,2))
  val+=m*(2+4*k*k+4*l*l)
 for q in range(2):positive([[M[q][i][j] for j in active] for i in active])
 return val
a=newcert((2,1,1,1),(-399,339,339,1558),(0,639,639,457),[(0,1,26),(0,2,26),(1,2,40)],[(0,j,F(9,10),l,m) for j in (1,2) for l,m in [(F(3,10),409),(F(4,10),582)]])
b=newcert((0,1,2,2),(0,-400,1559,151),(0,1409,0,0),[],[(3,1,F(17,10),F(4,10),219),(3,1,F(18,10),F(4,10),59),(3,1,F(18,10),F(5,10),237)])
check(a==F(2153112,100));check(b==F(2140272,100))
print("new orbit exact bounds",a,b)
for C in combinations(range(16),5):
 check(sum(sum(1 if not x&(1<<i) else -1 for x in C)**2 for i in range(4))<=36)
l=F(74767439,10**8);u=F(74767440,10**8);check(l**4<F(5,16)<u**4)
lower=80*(479*4*l**3*(1-u)+342*6*l*l*(1-u)**2-14*4*u*(1-l)**3-808*(1-l)**4)
check(lower>21692);check(342*55+137*36==23742)
check(F(21692-21532,23742-21532)==F(16,221)>F(723,10000))
check(F(160,20592)>F(777,100000));check(F(160,18400)>F(869,100000))
print("PASS",checks,"exact assertions")
