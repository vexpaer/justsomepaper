"""Exact mixed-scalar sliding-window Smith replay (Python/SymPy)."""
import random
from collections import Counter
from functools import reduce
from itertools import product
from math import prod
from sympy import Matrix, eye, zeros, diag, kronecker_product, ZZ, Rational, factorint
from sympy.matrices.normalforms import smith_normal_form
rng=random.Random(191826)
stats=Counter()
def block(M,i,j,N):return M[i*N:(i+1)*N,j*N:(j+1)*N]
def setblock(M,i,j,X,N):M[i*N:(i+1)*N,j*N:(j+1)*N]=X
def val(x,p):
 x=abs(int(x))
 if not x:return 10**9
 n=0
 while x%p==0:n+=1;x//=p
 return n
def locint(M,p):return all(int(x.q)%p for x in M)
def snf(M):return sorted(abs(int(x)) for x in smith_normal_form(M,domain=ZZ).diagonal())
def pv(M,p,E):
 # independent least-valuation elimination over Z/(p^(E+1)).
 q=p**(E+1);a=[[int(x)%q for x in row] for row in M.tolist()];n=len(a);out=[]
 for k in range(n):
  e,i,j=min((val(a[i][j],p),i,j) for i in range(k,n) for j in range(k,n))
  assert e<=E
  a[k],a[i]=a[i],a[k]
  for row in a:row[k],row[j]=row[j],row[k]
  v=p**e;u=pow(a[k][k]//v,-1,q//v)
  for i in range(k+1,n):
   if a[i][k]:
    c=a[i][k]//v*u%(q//v)
    for j in range(k+1,n):a[i][j]=(a[i][j]-c*a[k][j])%q
    a[i][k]=0
  out.append(e);stats['local pivots']+=1
 return out
def underlying(X,B,r,check_window=False):
 N=X[0].rows;m=len(X);ss=[int((x*x)[0,0]) for x in X];L=reduce(lambda a,b:a*b,X,eye(N))
 for x,s in zip(X,ss):
  assert x*x==s*eye(N) and s
  assert all(x*y==y*x for y in X)
 A=diag(*[-x.inv() for x in X])+B
 assert all(not any(block(B,i,j,N)) for i in range(m) for j in range(i,m))
 Xinv=A.inv()
 assert all(x.q==1 for x in Xinv)
 K=diag(*([L]*m))*Xinv**r
 D=diag(*[(-1)**r*L*x**r for x in X])
 stats['cases']+=1
 # Verify inverse identity from actual original window products, not from A.
 if check_window:
  b=m+r;M=eye(b*N)
  for j,x in enumerate(X):
   T=diag(*([x]*b))
   for i in range(j,j+r):setblock(T,i,i+1,eye(N),N)
   M=M*T
  P=M[:r*N,m*N:];T=M[:r*N,:m*N];U=M[r*N:,m*N:];C=M[r*N:,:m*N]
  assert P.det()==1
  assert C-U*P.inv()*T==K
  stats['actual window corners']+=1
  if b*N<=55:
   assert snf(M)==snf(diag(eye(r*N),D))
   stats['full integer Smith']+=1
 else:
  if K.rows<=28:
   assert snf(K)==snf(D)
   stats['full integer Smith']+=1
 for p in set().union(*(factorint(abs(s)).keys() for s in ss)):
  a=[val(s,p) for s in ss]
  # Construct the p-integral similarity explicitly; each operation tracked.
  Z=A.copy();S=eye(m*N)
  for d in range(1,m):
   for j in range(m-d):
    i=j+d
    if a[i]==a[j]:continue
    # The gap inverse is computed formulaically, verified against actual gap.
    G=(ss[i]*X[j]+ss[j]*X[i])/Integer(ss[i]-ss[j])
    assert locint(G,p)
    assert G*(block(Z,i,i,N)-block(Z,j,j,N))==eye(N)
    C=-G*block(Z,i,j,N);assert locint(C,p)
    E=zeros(m*N);setblock(E,i,j,C,N)
    Z=(eye(m*N)-E)*Z*(eye(m*N)+E)
    S=S*(eye(m*N)+E)
    assert not any(block(Z,i,j,N));stats['gap eliminations']+=1
  assert locint(S,p) and locint(S.inv(),p)
  assert Z==S.inv()*A*S
  assert all(not any(block(Z,i,j,N)) for i in range(m) for j in range(i) if a[i]!=a[j])
  assert all(locint(block(Z,i,j,N),p) for i in range(m) for j in range(i))
  Q=diag(*[(-1)**r*x**r for x in X])*Z**r
  assert locint(Q,p) and Q.det()==1
  assert all(block(Q,i,i,N)==eye(N) for i in range(m))
  stats['local equivalences']+=1
  # Separate modular Smith check, no use of gap operations.
  if K.rows<=96:
   E=sum(a)+r*max(a)
   assert pv(K,p,E)==pv(D,p,E)
   stats['local spectra']+=1
 return K,D
from sympy import Integer
def scalarcase(m,r):
 N=rng.choice([1,2,3]);X=[rng.choice([-6,-4,-3,-2,-1,1,2,3,4,6])*eye(N) for _ in range(m)]
 B=zeros(m*N)
 for i in range(m):
  for j in range(i):setblock(B,i,j,Matrix(N,N,[rng.randint(-2,2) for _ in range(N*N)]),N)
 underlying(X,B,r)
for _ in range(48):scalarcase(rng.randint(2,5),rng.randint(1,6))
# Non-scalar commuting matrices, common square root and arbitrary scalar multipliers.
for _ in range(36):
 m=rng.randint(2,5);r=rng.randint(1,6);s=rng.choice([-3,2,3,5,6]);R=Matrix([[0,s],[1,0]])
 X=[rng.choice([-3,-2,-1,1,2,3])*(R if rng.randrange(2) else eye(2)) for j in range(m)]
 B=zeros(2*m)
 for i in range(1,m):setblock(B,i,i-1,eye(2),2)
 underlying(X,B,r,True)
# Independent tensor axes; small exact local Smith lists.
def axis(Cs,r):
 m=len(Cs);ds=[c.rows for c in Cs];N=prod(ds)
 X=[kronecker_product(*[c if j==i else eye(c.rows) for j,c in enumerate(Cs)]) for i in range(m)]
 B=zeros(m*N)
 for i in range(1,m):setblock(B,i,i-1,eye(N),N)
 # Large tensor examples use independent local modular comparison via original M & block diag D.
 if m*N<=24:
  K,D=underlying(X,B,r,True)
 else:
  b=m+r;M=eye(b*N);L=reduce(lambda a,b:a*b,X,eye(N))
  for j,x in enumerate(X):
   T=diag(*([x]*b))
   for i in range(j,j+r):setblock(T,i,i+1,eye(N),N)
   M=M*T
  D=diag(eye(r*N),*[(-1)**r*L*x**r for x in X])
  if all(abs(x)<=1 for c in Cs for x in c):
   assert all(abs(x)<=1 for x in M)
   stats['actual signed matrices']+=1
  for p in set().union(*(factorint(abs(int((c*c)[0,0]))).keys() for c in Cs)):
   a=[val((c*c)[0,0],p) for c in Cs];E=sum(a)+r*max(a)
   got=pv(M,p,E);want=pv(D,p,E)
   assert got==want
   stats['window modular spectra']+=1
   # independent convolution from local integer Smith factors.
   coeff=Counter()
   local=[Counter(val(v,p) for v in snf(c)) for c in Cs]
   for i in range(m):
    h=Counter({0:1})
    for j in range(m):
     if r%2 and j==i: h=Counter({e:n*ds[i] for e,n in h.items()});continue
     t=Counter()
     for e,n in h.items():
      for f,k in local[j].items():t[e+f]+=n*k
     h=t
    shift=(r//2 if r%2==0 else (r+1)//2)*a[i]
    for e,n in h.items():coeff[e+shift]+=n
   coeff[0]+=r*N
   assert Counter(got)==coeff
   stats['convolutions']+=1
for ss in [(2,3,4),(8,2,3),(2,1,6),(4,6,9),(6,10,15),(2,-3,2),(-2,3,8),(9,4,2)]:
 for r in (1,2,3,4):
  axis([Matrix([[0,s],[1,0]]) for s in ss],r)
# Signed axes from doubled Hadamard/orthogonal conference (mixed sign scalars).
H=Matrix([[1,1],[1,-1]])
C2=zeros(4);C2[:2,2:]=H;C2[2:,:2]=H
C3=Matrix([[0,1,1,1],[-1,0,1,-1],[-1,-1,0,1],[-1,1,-1,0]])
assert C3*C3==-3*eye(4)
for Cs in [(C2,C3),(C3,C2),(C2,C3,Matrix([[0,1],[1,0]]))]:
 for r in (1,2,3):axis(Cs,r)
# Independent arbitrary Y, including singular nonzero Y and Y=I.
for case in range(40):
 m=rng.randint(2,5);r=rng.randint(1,5);N=2
 X=[rng.choice([-6,-4,-3,-2,-1,1,2,3,4,6])*eye(N) for _ in range(m)]
 Y=diag(*rng.choice([(1,0),(2,0),(0,0),(1,1),(2,3),(-2,5)]))
 B=zeros(m*N)
 for i in range(m):
  for j in range(i):setblock(B,i,j,diag(rng.randint(-3,3),rng.randint(-3,3)),N)
 A=diag(*[-x.inv() for x in X])+B
 assert snf(diag(*([Y]*m))*A.inv()**r)==snf(diag(*[(-1)**r*Y*x**r for x in X]))
 stats['arbitrary Y Smith']+=1
print(dict(stats))
print('PASS mixed scalars, prime-local gap elimination, arbitrary centralizer lower blocks, original window corner, exact Smith spectra and convolution')
# Explicit signed mixed-prime 64-by-64 witness, ordinary integer Smith.
M=eye(64)
for j,x in enumerate([kronecker_product(C2,eye(4)),kronecker_product(eye(4),C3)]):
 T=diag(*([x]*4))
 for i in range(j,j+2):setblock(T,i,i+1,eye(16),16)
 M=M*T
assert all(abs(x)<=1 for x in M)
assert Counter(snf(M))=={1:40,6:16,36:8}
print('PASS actual signed 64x64 integer Smith: 40 units; 16 factors 6; 8 factors 36')
