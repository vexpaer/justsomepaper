"""Independent rational tight-frame audit of local and pair bounds."""
from verify_short import *
from itertools import product
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def mul(A,B):
 n=len(A);return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)]for i in range(n)]
def run(vecs):
 n=len(vecs);B=[[F(dot(u,v)**2,dot(u,u)*dot(v,v))for v in vecs]for u in vecs]
 q=F(3,n-3);a=F(n-12,4*(n-3))
 Q=[[q*(B[i][j]-int(i==j))for j in range(n)]for i in range(n)]
 assert all(sum(row)==1 for row in Q)
 A={1:Q}
 for l in range(2,9):A[l]=mul(A[l-1],Q)
 mu={l:sum(A[l][i][i]for i in range(n))/n for l in A}
 t2=F(7,8)*(n*mu[2]-1-(n-9)*q*q-8*a*a)
 # exact outward t interval without depending on numerical eigenvalues
 Tlo=F(isqrt(t2.numerator*10000//t2.denominator),100);Thi=Tlo+F(1,100)
 assert Tlo*Tlo<=t2<=Thi*Thi
 box=(Tlo,Thi,a,F(1));co,c,v=coeffs(n,box)
 for l in range(2,8):assert mu[l]>=v[l-2]
 for k,(i,j,t,l,g) in enumerate(options):
  a0,b0=events[i];x,y=events[j];s=sorted({a0,b0,x,y});l1,l2,cross=geometry(i,j)
  if cross:
   lens=[s[j+1]-s[j] for j in range(3)]
   prob=sum(prod(A[h][u][v] for h in lens)for u in range(n)for v in range(n))/n
  else:
   sep=x-b0 if b0<x else a0-y if y<a0 else 0
   if sep:prob=sum(A[l1][u][u]*A[sep][u][v]*A[l2][v][v] for u in range(n)for v in range(n))/n
   else:prob=sum(A[l1][u][u]*A[l2][u][u]for u in range(n))/n
  col=21+k
  upper=-sum(co[h-2][col]*mu[h]for h in range(2,8))-c[col]
  assert prob<=upper,(n,i,j,t,l,g,prob,upper)
 print(n,'frame exact',len(options),'pair bounds; t²=',t2)
e=[(1,0,0),(0,1,0),(0,0,1)]
cube=list(product([-1,1],repeat=3))
ob=[(1,2,2),(2,1,-2),(2,-2,1)] # mutually orthogonal, equal norm
assert all(dot(ob[i],ob[j])==0 for i,j in combinations(range(3),2))
run(cube+e+ob)
run(e+ob+e+ob+e)
run(cube+cube)
