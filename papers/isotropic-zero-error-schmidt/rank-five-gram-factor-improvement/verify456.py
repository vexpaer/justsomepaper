from fractions import Fraction as Q
from itertools import permutations
from math import comb
import json, pathlib, sympy as sp, numpy as np
DATA=json.load(open(pathlib.Path(__file__).with_name('new456.json')))
def moments(X,n):
 L=1<<n
 assert len(X)==L and all(len(x)==5 for x in X)
 assert sp.Matrix(X).to_DM().rank()==5
 P=[[sum(x*y for x,y in zip(X[i],X[j])) for j in range(L)] for i in range(L)]
 norm=sum(x*x for row in P for x in row); assert norm>0
 m=[]
 for S in range(L):
  a=[i for i in range(L) if i&S==0]; b=[i for i in range(L) if i&~S==0]
  m.append(Q(sum(sum(P[i|k][j|k] for k in b)**2 for i in a for j in a),norm))
 R=[sum((-1)**((U^S).bit_count())*m[S] for S in range(L) if S&~U==0) for U in range(L)]
 A=[0]*L
 for x in range(L):
  for z in range(L):
   sr=sum((-1)**((i&z).bit_count())*P[i^x][i] for i in range(L))
   A[x|z]+=sr*sr
 assert sum(A)==L*norm
 assert [Q(sum((-1)**((U&S).bit_count())*A[S] for S in range(L)),L*norm) for U in range(L)]==R
 return R
def select_mod(cols,L):
 p=1000000007; basis={}; sel=[]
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
def check(data):
 n=data['n']; L=1<<n; f=Q(data['F']); r=2*f-1
 R=[moments(X,n) for X in data['factors']]
 B=sp.Matrix.hstack(*(sp.Matrix([sum(c[U] for U in range(L) if U.bit_count()==j) for j in range(n+1)]) for c in R))
 y=sp.Matrix([comb(n,j)*r**j for j in range(n+1)]); w=B.inv()*y
 assert min(w)>0 and sum(w)==1 and B*w==y
 assert 4<(2*f)**n<5
 assert (2*(f-Q(1,10**16)))**n>4
 assert f-Q(1,10**16)>Q({4:"0.7466605390",5:"0.6896791071",6:"0.6538152260"}[n])
 ub=Q(data['upper']); assert (2*ub)**n>5
 print('n',n,'F',float(f),'min weight',float(min(w)),'gap bound',float(ub-f),flush=True)
 ps=list(permutations(range(n)))
 cols=[];ww=[]
 for c,a in zip(R,w):
  orbit=set(tuple(c[sum((1<<p[i]) for i in range(n) if U>>i&1)] for U in range(L)) for p in ps)
  orbit=sorted(orbit)
  for cp in orbit:cols.append(cp);ww.append(Q(a)/len(orbit))
 # symmetry verifies full Walsh mask mixture exactly
 assert all(sum(t*c[i] for t,c in zip(ww,cols))==r**i.bit_count() for i in range(L))
 piv=select_mod(cols,L)
 C=[[cols[j][i] for j in piv] for i in range(L)]
 # numerical inverse converted to exact rational, certify with Neumann bound
 Uf=np.linalg.inv(np.array(C,float)); U=[[Q(str(x)) for x in row] for row in Uf]
 err=max(sum(abs((1 if i==j else 0)-sum(U[i][k]*C[k][j] for k in range(L))) for j in range(L)) for i in range(L))
 assert err<Q(1,2),err
 v=2*max(sum(abs(x) for x in row) for row in U)
 eps=Q(1,10**16)
 assert v*2*n*eps < min(ww[i] for i in piv)
 print('full-mask cols',len(cols),'pivots',len(piv),'inverse bound',float(v),'Neumann err',float(err),'min pivot weight',float(min(ww[i] for i in piv)),'radius',float(eps),flush=True)
for data in DATA.values():check(data)
