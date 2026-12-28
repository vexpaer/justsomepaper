from fractions import Fraction as Q
from itertools import permutations
from math import comb
import json,pathlib,sympy as sp,numpy as np
DATA=json.load(open(pathlib.Path(__file__).with_name('endpoint56.json')))
def moments(X,n):
 L=1<<n; X=sp.Matrix(X); assert X.shape==(L,5)
 G=X.T*X;det=int(G.det());assert det>0
 P=(X*G.adjugate()*X.T); assert P*P==det*P and sp.trace(P)==5*det
 P=[[int(P[i,j]) for j in range(L)] for i in range(L)]
 denom=5*det**2
 m=[]
 for S in range(L):
  a=[i for i in range(L) if i&S==0];b=[i for i in range(L) if i&~S==0]
  m.append(Q(sum(sum(P[i|k][j|k] for k in b)**2 for i in a for j in a),denom))
 R=[sum((-1)**((U^S).bit_count())*m[S] for S in range(L) if S&~U==0) for U in range(L)]
 A=[0]*L
 for x in range(L):
  for z in range(L):
   sr=sum((-1)**((i&z).bit_count())*P[i^x][i] for i in range(L))
   A[x|z]+=sr*sr
 assert sum(A)==L*denom
 assert [Q(sum((-1)**((U&S).bit_count())*A[S] for S in range(L)),L*denom) for U in range(L)]==R
 assert R[0]==1 and sum(R)==5
 return R
def select_mod(cols,L):
 p=1000000007;basis={};sel=[]
 for i,c in enumerate(cols):
  assert all(x.denominator%p for x in c)
  v=[(x.numerator*pow(x.denominator,-1,p))%p for x in c]
  for j,b in sorted(basis.items()):
   if v[j]:v=[(a-v[j]*z)%p for a,z in zip(v,b)]
  j=next((j for j,x in enumerate(v) if x),None)
  if j is None:continue
  a=pow(v[j],-1,p);basis[j]=[(a*x)%p for x in v];sel.append(i)
  if len(sel)==L:return sel
 raise AssertionError('rank')
def interval(poly,lo,hi):
 # poly[i] times r**i; r positive
 return sum(c*(lo if c>=0 else hi)**i for i,c in enumerate(poly)),sum(c*(hi if c>=0 else lo)**i for i,c in enumerate(poly))
def check(data):
 n=data['n'];L=1<<n
 # unique r with (1+r)^n=5 and r>=0, bracket exactly
 lo,hi=Q(0),Q(1)
 for _ in range(120):
  m=(lo+hi)/2
  if (1+m)**n<5:lo=m
  else:hi=m
 assert (1+lo)**n<5<(1+hi)**n
 R=[moments(X,n) for X in data['factors']]
 assert len(R)==n
 B=sp.Matrix.hstack(*(sp.Matrix([sum(c[U] for U in range(L) if U.bit_count()==j) for j in range(n)]) for c in R))
 C=B.inv(); polys=[[Q(C[i,j])*comb(n,j) for j in range(n)] for i in range(n)]
 assert B*sp.Matrix(polys)==sp.diag(*(comb(n,j) for j in range(n)))
 assert [sum(p[j] for p in polys) for j in range(n)]==[1]+[0]*(n-1)
 lows=[interval(p,lo,hi)[0] for p in polys];assert min(lows)>0
 print('n',n,'F interval',float((1+lo)/2),float((1+hi)/2),'minimum weight>',float(min(lows)),flush=True)
 # Full mask affine hyperplane: each projector sum R_U=5 R_empty. Omit full-mask row.
 ps=list(permutations(range(n)));cols=[];ww=[];wpol=[]
 for c,a,p in zip(R,lows,polys):
  orbit=set(tuple(c[sum((1<<p[i]) for i in range(n) if U>>i&1)] for U in range(L)) for p in ps)
  orbit=sorted(orbit)
  # Each orbit is permutation-invariant. An explicit exact average independently verifies the size-class moments.
  for i in range(L-1):
   j=i.bit_count(); assert sum(cp[i] for cp in orbit)*comb(n,j)==len(orbit)*sum(c[U] for U in range(L) if U.bit_count()==j)
  for cp in orbit:cols.append(cp[:-1]);ww.append(a/len(orbit))
 # Orbit averages and exact coefficient solve above certify all retained masks.
 piv=select_mod(cols,L-1);C=[[cols[j][i] for j in piv] for i in range(L-1)]
 Uf=np.linalg.inv(np.array(C,float));U=[[Q(str(x)) for x in row] for row in Uf]
 err=max(sum(abs((1 if i==j else 0)-sum(U[i][k]*C[k][j] for k in range(L-1))) for j in range(L-1)) for i in range(L-1))
 assert err<Q(1,2)
 v=2*max(sum(abs(x) for x in row) for row in U)
 eps=Q(1,10**14)
 assert v*2*n*eps<min(ww[i] for i in piv)
 print('full-mask cols',len(cols),'pivots',len(piv),'inverse bound',float(v),'Neumann err',float(err),'min pivot weight lower',float(min(ww[i] for i in piv)),'surface radius',float(eps),flush=True)
 # exact nonzero denominator and below rank 4 impossible; factors FW>5 at previous lower point
 assert (1+lo-2*eps)**n>4
for data in DATA.values():check(data)
