"""Independent exact path enumeration and multiplier identities on qutrit frames."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from reducer import calc
from verify import bound
# Exact Gaussian-integer dot product; complex values here always small integers.
def fidelity(u,v):
 a=sum(x.conjugate()*y for x,y in zip(u,v))
 nu=sum(int(x.real)**2+int(x.imag)**2 for x in u);nv=sum(int(y.real)**2+int(y.imag)**2 for y in v)
 return F(int(a.real)**2+int(a.imag)**2,nu*nv)
def rotate(v,i,j,a,b,phase):
 # integer-scaled unitary two-plane with phases ±1,±i; remaining coordinate scaled by 5.
 w=[5*x for x in v];w[i]=a*v[i]+b*phase*v[j];w[j]=-b*phase.conjugate()*v[i]+a*v[j]
 return w
std=[(1+0j,0j,0j),(0j,1+0j,0j),(0j,0j,1+0j)]
tet=[tuple(complex(x) for x in v) for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
def orient(B,s):
 C=list(B)
 for k in range(2):
  i=(s+k)%3;j=(i+1)%3;phase=[1+0j,1j,-1+0j,-1j][(s+k)%4]
  C=[rotate(v,i,j,3,4,phase) for v in C]
 return C
def gram(n,s):
 parts={10:[tet,std,std],11:[tet,tet,std],12:[std,std,std,std]}[n]
 vs=[v for j,B in enumerate(parts) for v in orient(B,s+j)]
 return [[fidelity(u,v) for v in vs] for u in vs]
def matmul(A,B):
 n=len(A);return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)]for i in range(n)]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,c):return [[c*x for x in a]for a in A]
def integral(A):
 d=lcm(*(v.denominator for a in A for v in a));return [[int(v*d) for v in a]for a in A],d
def direct(C):
 n=len(C);X,d=integral(C)
 D={(1<<i,i):1 for i in range(n)}
 for j in range(7):
  E={}
  for (mask,i),v in D.items():
   for k,w in enumerate(X[i]):
    if mask>>k&1 or not w:continue
    e=mask|1<<k,k;E[e]=E.get(e,0)+v*w
  D=E
 return F(sum(D.values()),d**7)
def audit(B,m):
 n=len(B);Id=[[F(i==j)for j in range(n)]for i in range(n)];J=[[F(1)]*n for _ in range(n)]
 C=add(B,scale(Id,-1));G=add(B,scale(J,-F(1,3)));D=add(G,scale(Id,-m))
 assert all(sum(a)==F(n,3)-1 for a in C)
 K=[C,matmul(G,D)]
 for _ in range(2,8):K.append(matmul(K[-1],D))
 q=F(n,9)-m/3;beta=m-1;alpha=m-2
 assert matmul(C,C)==add(add(add(scale(J,q),scale(Id,beta)),scale(C,alpha)),K[1])
 checks=n*n
 for p in range(1,4):
  assert all(sum(r)==0 for r in K[p])
  assert matmul(C,K[p])==add(scale(K[p],beta),K[p+1]);checks+=n*n
  for t in range(1,4):
   assert matmul(K[p],K[t])==add(scale(K[p+t],m),K[p+t+1]);checks+=n*n
 IK=[integral(A)for A in K];A=calc(n,m);total=F(0);ops=0
 for (v,edges),w in A.items():
  den=1
  for _,_,c in edges:den*=IK[c][1]
  S=0
  for labels in product(range(n),repeat=v):
   z=1
   for i,j,c in edges:z*=IK[c][0][labels[i]][labels[j]]
   S+=z
  total+=w*F(S,den);ops+=n**v
 assert total==direct(C)
 return ops,checks
if __name__=='__main__':
 ops=checks=0
 for n in (10,11,12):
  for s in (0,2):
   a,b=audit(gram(n,s),F(n,12));ops+=a;checks+=b
   print(n,s,"exact",a,b)
 # Complete set of four mutually unbiased bases in complex dimension 3:
 # three vectors per basis; overlaps zero inside and 1/3 across bases.
 B=[[F(i==j) if i//3==j//3 else F(1,3) for j in range(12)]for i in range(12)]
 a,b=audit(B,F(1));ops+=a;checks+=b
 C=[[x-F(i==j) for j,x in enumerate(row)]for i,row in enumerate(B)]
 G=[[x-F(1,3)for x in row]for row in B]
 assert matmul(G,G)==G
 assert direct(C)<=bound(12,F(0))[0]
 print("MUB exact",a,b,"path",direct(C))
 print("PASS",ops,"mapped assignments",checks,"matrix identities")
