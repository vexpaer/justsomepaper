"""Exact compatibility and a certified continuation interval for n=7."""
from fractions import Fraction
from itertools import product
from math import lcm, factorial, prod
from pathlib import Path
from flint import fmpz_mat, fmpq_mat, fmpq
import numpy as np
import gzip, json
from polyblocks import P, A, IX, cyc, inv, mul, index, probes

N=7
here=Path(__file__).resolve().parent
seed=json.loads(gzip.decompress((here/'certificate7-limit.json.gz').read_bytes()))
recipe=json.loads((here/'certificate7-tail-parameters.json').read_text())
assert seed['y']=='0'
groups=seed['gram']
keys,hist,labels,ind=index(N)
assert len(labels)==154
counts=[(p,ind[sum(keys[i] for i in p)],factorial(N)//prod(factorial(p.count(i)) for i in range(6))) for p in hist]
left=[IX[mul(A,p)] for p in P]
def objective(y):
 g=y+1
 c=[(g+1)**cyc(p)*y**(3-cyc(p)) for p in P]
 f=[x-c[j] for x,j in zip(c,left)]
 zc=[(g+1)**(cyc(p)-1)*y**(3-cyc(p)) for p in P]
 T=[0]*len(labels);U=[0]*len(labels)
 for p,o,w in counts:
  T[o]+=w*prod(zc[i] for i in p);U[o]+=w*prod(f[i] for i in p)
 return np.array([g**7*(64*(g+1)**4*t-u) for t,u in zip(T,U)],dtype=object)
def blocks(y):
 g=y+1;probe=probes(N,g)
 out=[]
 for lab,sel,r,K,X,H in groups:
  Q=np.array(probe(lab,sel,r),dtype=object)
  W=np.array([[a*g**e for a,e in zip(kr,xr)] for kr,xr in zip(K,X)],dtype=object)
  J=W@Q@W.T
  i,k=np.triu_indices(len(K))
  out.append(J[:,i,k]*(1+(i!=k)))
 return np.hstack(out)
def coefficients(values):
 # Newton's forward basis with exact integer coefficient reconstruction.
 out=np.zeros((len(values),)+values[0].shape,dtype=object)
 bas=[1]
 for k in range(len(values)):
  for j,p in enumerate(bas):
   if p:out[j]+=p*values[0]
  if len(values)==1:break
  v=np.diff(values,axis=0)
  assert np.all(v%(k+1)==0)
  values=list(v//(k+1))
  bas=[a-k*b for a,b in zip([0]+bas,bas+[0])]
 return out

maxe=max(e for *_,X,H in groups for rr in X for e in rr)
da=2*N+2*maxe;db=4*N
AA=coefficients([blocks(y) for y in range(da+1)])
BB=coefficients([objective(y) for y in range(db+1)])
def pairs(v):
 if not v:
  yield ();return
 i=v[0]
 for j in v[1:]:
  for sub in pairs(tuple(k for k in v if k not in (i,j))):
   yield ((i,j),)+sub
matchings=[(i,m) for i in range(N) for m in pairs(tuple(j for j in range(N) if i!=j))]
assert len(matchings)==105
def left_null(y):
 t=y+2
 L=fmpz_mat([[(t**(cyc(mul(inv(p),q))-1))*y**(3-cyc(mul(inv(p),q))) for q in P] for p in P])
 Q,den=L.inv(integer=False).numer_denom()
 assert den
 C=Q.tolist();s=[v[0]+v[1] for v in C]
 return np.array([int(sum(s[o[k]]*prod(C[o[i]][o[j]] for i,j in h) for k,h in matchings)) for o in labels],dtype=object)
# The adjugate of L is degree at most 10. There are four factors.
# numer_denom may differ from the adjugate by a common nonzero factor
# at each sample; the checks are homogeneous in that vector.
degree=40+max(da,db)
nodes=[i for i in range(degree+2) if i!=2]
assert len(nodes)==degree+1
for y in nodes:
 w=left_null(y)
 assert any(w)
 if y==0:assert w[0]!=0
 assert np.all(w@np.polynomial.polynomial.polyval(y,AA)==0),(y,"null")
 assert w@np.polynomial.polynomial.polyval(y,BB)==0,(y,"rhs")

rows=recipe['rows'];cols=recipe['cols']
assert len(rows)==len(cols)==153 and len(set(rows))==len(set(cols))==153
z=[]
W=[];floor=fmpq(1);dmax=0;den=recipe['basis_denominator']
for (lab,sel,r,K,X,H),L0 in zip(groups,recipe['basis_blocks'],strict=True):
 d=len(K);dmax=max(dmax,d)
 U=np.array(L0,dtype=object)
 assert U.shape==(d,d)
 i,j=np.triu_indices(d)
 V=U[i[:,None],i]*U[j[:,None],j]
 V[:,i!=j]+=(U[i[:,None],j]*U[j[:,None],i])[:,i!=j]
 W.append(V)
 H0=fmpq_mat(d,d);h=list(map(Fraction,H));z.extend(h)
 for u,v,t in zip(i,j,h):H0[u,v]=H0[v,u]=fmpq(t.numerator,t.denominator)
 L=fmpq_mat(L0).inv()*den
 Y=L*H0*L.transpose()
 floor=min(floor,min(Y[u,u]-sum(abs(Y[u,v]) for v in range(d) if u!=v) for u in range(d)))
assert floor>0 and len(z)==AA.shape[-1]
mask=np.full(len(z),-1)
mask[cols]=np.arange(len(cols))
def minor(a):
 T=np.empty((len(rows),len(cols)),dtype=object);start=0
 for F in W:
  d=len(F);out=mask[start:start+d];src=np.flatnonzero(out>=0)
  if len(src):T[:,out[src]]=a[:,start:start+d]@F[:,src]
  start+=d
 return fmpz_mat(T.tolist())
# Invertibility of this minor plus the polynomial left-null relation imply
# rank exactly 153 on the certified interval.
P=fmpq_mat(minor(AA[0,rows,:])).inv()
num,den0=P.numer_denom()
t=lcm(*(v.denominator for v in z),2**(4*N))
anch=np.array([v.numerator*(t//v.denominator) for v in z],dtype=object)
bind=BB[:,rows]*(t//2**(4*N))
a=AA[:,rows,:]
assert np.array_equal(bind[0],a[0]@anch)
d=recipe['dimension']; y0=fmpq(2,d-1)
assert 0<y0<=1
bE=fmpq(0); bR=fmpq(0)
for j in range(1,max(len(AA),len(BB))):
 if j<len(AA):
  E=num*minor(a[j])
  bE+=fmpq(max(sum(abs(v) for v in row) for row in E.tolist()),den0)*y0**j
 rhs=(bind[j] if j<len(BB) else np.zeros(len(rows),dtype=object))-(a[j]@anch if j<len(AA) else 0)
 w=num*fmpz_mat(len(rows),1,rhs.tolist())
 bR+=fmpq(max(abs(v) for v in w.entries())*den**2,t*den0)*y0**j
assert bE<=fmpq(1,2) and 4*dmax*bR<=floor
print(f"Seven-copy tail: exact compatibility and positivity for all d >= {d}.")
