from math import gcd,lcm
from itertools import combinations
from fractions import Fraction
import random
from sympy import Matrix,zeros,eye,ZZ
from sympy.matrices.normalforms import smith_normal_form
INF=10**30
def vp(x,p):
 if not x:return INF
 x=abs(x);a=0
 while x%p==0:x//=p;a+=1
 return a
def dp_sun(leaves,edges):
 # edges[i] joins vertex i and i+1 mod n. Leaf[i] incident on vertex i.
 n=len(leaves); assert n==len(edges) and n>=4 and n%2==0
 out=[[INF,INF] for h in range(n+1)]
 for close in (0,1):
  # Closing edge counted at start; mark first vertex occupied.
  states={(close,close,0):(edges[-1] if close else 0)}
  for i in range(n):
   new={}
   for (occ,h,flag),val in states.items():
    # Last vertex is already occupied by the conditioned edge if close=1.
    if i==n-1 and close:
     if occ:continue
     occ=1
    choices=[(0,0,0,0)]
    if not occ:
     choices.append((0,1,1,leaves[i]))
     if i<n-1 and not (i==n-2 and close):choices.append((1,1,0,edges[i]))
    for nxt,dh,fl,c in choices:
     key=(nxt,h+dh,flag|fl)
     new[key]=min(new.get(key,INF),val+c)
   states=new
  for (occ,h,flag),val in states.items():
   assert not occ and h<=n
   out[h][flag]=min(out[h][flag],val)
 return out
def cycle_smith(a,b,c,e,p):
 L=len(a)
 # Row bottom i connects top col i by c_i, top col (i+1)%L by e_i.
 # Cycle core order [top0,bottom0,top1,bottom1,...].
 leaves=sum(([vp(a[i],p),vp(b[i],p)] for i in range(L)),[])
 edges=sum(([vp(c[i],p),vp(e[i],p)] for i in range(L)),[])
 out=dp_sun(leaves,edges)
 det=prod(c)+(-1)**(L-1)*prod(e)
 ds=[min(v) if h!=L else min(v[1],vp(det,p)) for h,v in enumerate(out)]
 assert ds[0]==0 and all(ds[i]>=ds[i-1] for i in range(1,2*L+1))
 return [ds[i]-ds[i-1] for i in range(1,2*L+1)]
def prod(a):
 n=1
 for v in a:n*=v
 return n
def block(a,b,c,e):
 L=len(a);M=zeros(2*L)
 for i in range(L):
  M[i,i]=a[i];M[L+i,L+i]=b[i];M[L+i,i]=c[i];M[L+i,(i+1)%L]=e[i]
 return M
def local(A,p):
 M=[list(map(Fraction,row)) for row in A.tolist()];n=len(M);ret=[]
 def val(x):
  if not x:return INF
  return vp(x.numerator,p)-vp(x.denominator,p)
 for k in range(n):
  i,j=min(((i,j) for i in range(k,n) for j in range(k,n)),key=lambda t:val(M[t[0]][t[1]]))
  v=val(M[i][j]);assert v<INF
  M[k],M[i]=M[i],M[k]
  for row in M:row[k],row[j]=row[j],row[k]
  pivot=M[k][k]
  for i in range(k+1,n):
   if not M[i][k]:continue
   mul=M[i][k]/pivot
   for j in range(k+1,n):M[i][j]-=mul*M[k][j]
   M[i][k]=0
  ret.append(v)
 return ret
def smith(A):
 S=smith_normal_form(A,domain=ZZ)
 return [abs(int(S[i,i])) for i in range(S.rows)]
def actual_cycle(X,Z,Y):
 n=X.rows
 # After outside unit triangular multipliers remove two inverse-power factors.
 R=Y*X**2*Z**2*(X+Z)
 A=Y*X**4;B=Y*Z**4
 # Determine top rows per input and bottom cols per output.
 def permutation(M):
  ret={}
  for j in range(n):
   i,=tuple(i for i in range(n) if M[i,j])
   ret[j]=i
  return ret
 # c from X term, e from Z term. Build core adjacency permutation whose edges align.
 C=Y*X**3*Z**2;E=Y*X**2*Z**3
 pc,pe,pa,pb=map(permutation,(C,E,A,B))
 inv_e={v:k for k,v in pe.items()};inv_b={v:k for k,v in pb.items()}
 cycles=[];seen=set()
 for start in range(n):
  if start in seen:continue
  arr=[];j=start
  while j not in seen:
   seen.add(j);arr.append(j);j=inv_e[pc[j]]
  assert j==start
  aa=[];bb=[];cc=[];ee=[]
  for i,j in enumerate(arr):
   r=pc[j];k=inv_b[r];nextj=arr[(i+1)%len(arr)]
   aa.append(int(A[pa[j],j]));bb.append(int(B[r,k]));cc.append(int(C[r,j]));ee.append(int(E[r,nextj]))
  cycles.append((aa,bb,cc,ee))
 return cycles, Matrix.vstack(Matrix.hstack(A,zeros(n)),Matrix.hstack(R,B))
def companion(k,s):
 M=zeros(k)
 for j in range(k):M[(j+1)%k,j]=s if j==k-1 else 1
 return M
from sympy import kronecker_product
def axes(k,l,s,t):return kronecker_product(companion(k,s),eye(l)),kronecker_product(eye(k),companion(l,t))
def window(X,Z):
 n=X.rows;b=6
 def blockwin(X,j):
  A=kronecker_product(eye(b),X);N=zeros(b)
  for i in range(j,j+4):N[i,i+1]=1
  return A+kronecker_product(N,eye(n))
 return blockwin(X,0)*blockwin(Z,1)
if __name__=='__main__':
 rng=random.Random(20261227);checks=0;cancel=0;minors=0
 for L in range(2,8):
  for t in range(25):
   a,b,c,e=[[rng.choice([-1,1])*rng.randint(1,30) for i in range(L)] for z in range(4)]
   if t==0:c=e=[1]*L
   if not prod(c)+(-1)**(L-1)*prod(e):cancel+=1
   A=block(a,b,c,e)
   S=smith(A)
   for p in (2,3,5,7):assert cycle_smith(a,b,c,e,p)==[vp(s,p) for s in S];checks+=1
 # explicit subset-minor enumeration, including zero cycle determinant and varying p-adic cancellation.
 for L in (2,3):
  for t in range(8):
   a,b,c,e=[[rng.choice([1,2,3,4,-2,-3]) for i in range(L)] for z in range(4)]
   if t==0:c=e=[1]*L
   A=block(a,b,c,e);pred=cycle_smith(a,b,c,e,2);n=2*L
   for h in range(1,n+1):
    best=INF
    for I in combinations(range(n),h):
     for J in combinations(range(n),h):
      best=min(best,vp(int(A.extract(I,J).det()),2));minors+=1
    assert best==sum(pred[:h])
 print('synthetic prime spectra',checks,'zero core determinants',cancel,'enumerated minors',minors,flush=True)
 cases=0;locs=0;wins=0
 for k,l in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4),(4,5),(5,5)]:
  for s,t in [(2,2),(-2,2),(3,4),(6,-3),(1,-1)]:
   X,Z=axes(k,l,s,t);Y=X*Z
   cs,A=actual_cycle(X,Z,Y)
   assert len(cs)==gcd(k,l) and all(len(c[0])==lcm(k,l) for c in cs)
   n=k*l;D=Matrix.diag(X,Z);W=Matrix.vstack(Matrix.hstack(-X.inv(),zeros(n)),Matrix.hstack(eye(n),-Z.inv()))
   YY=Matrix.diag(Y,Y)
   assert YY*D*W.inv()**2*D==A
   for p in (2,3,5):
    e=sorted(v for c in cs for v in cycle_smith(*c,p))
    assert e==local(A,p);assert e==local(YY*W.inv()**4,p);locs+=1
   if k*l<=12:
    actual=smith(window(X,Z));expected=smith(A)
    assert actual==[1]*(4*k*l)+expected;wins+=1
   cases+=1
 print('companion cases',cases,'prime direct inverse/reduction spectra',locs,'full window Smith comparisons',wins,flush=True)
 print('ALL EXACT CHECKS PASSED')
