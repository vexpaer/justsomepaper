"""Exact small-block basis for odd global-plane commutation and orthogonality."""
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd,prod
from flint import fmpz_mat
from polyblocks_fast import P,IX,A,mul,cyc,orbit

def sparse_basis(tags,n,orth=None):
 # Common simultaneous left/right action and inversion do not change a full orbit.
 bykey=defaultdict(list)
 for j,t in enumerate(tags):bykey[orbit(t,True)].append(j)
 if orth is None:
  j=tags.index(orbit((IX[A],)*n,False));orth={j:1}
 basis=[]
 equations=[]
 for key in sorted(bykey):
  js=bykey[key];sub=[tags[j] for j in js];ii={v:i for i,v in enumerate(sub)}
  assert len(js)<=9
  D=[]
  for p in sub:
   w=[0]*len(js)
   for q in P:
    left=orbit(tuple(IX[mul(q,P[j])] for j in p),False)
    right=orbit(tuple(IX[mul(P[j],q)] for j in p),False)
    w[ii[left]]+=1;w[ii[right]]-=1
   if any(w):
    D.append(w)
    equations.append({j:a for j,a in zip(js,w) if a})
  if not D:
   basis.extend({j:1} for j in js);continue
  W,k=fmpz_mat(D).nullspace()
  for kk in range(k):
   w=[int(W[j,kk]) for j in range(len(js))]
   g=gcd(*w)
   basis.append({j:a//g for j,a in zip(js,w) if a})
 coeff=[sum(orth.get(j,0)*a for j,a in v.items()) for v in basis]
 p=min((j for j,c in enumerate(coeff) if c),key=lambda j:(len(basis[j]),abs(coeff[j]),j))
 scale=coeff[p];out=[]
 for i,w in enumerate(basis):
  if i==p:continue
  if not coeff[i]:
   out.append(w);continue
  u={j:scale*a for j,a in w.items()}
  for j,a in basis[p].items():u[j]=u.get(j,0)-coeff[i]*a
  g=gcd(*u.values())
  out.append({j:a//g for j,a in u.items() if a})
 eqs=[orth]+equations
 if n<=13:
  for w in out:
   assert not any(sum(d.get(i,0)*a for i,a in w.items()) for d in eqs)
 return eqs,out

if __name__=='__main__':
 from polyblocks_fast import index
 from time import monotonic
 import sys,json
 for n in map(int,sys.argv[1:]):
  start=monotonic()
  tags=index(n,False)[2]
  D,W=sparse_basis(tags,n)
  print(n,len(tags),len(W),max(map(len,W)),monotonic()-start,flush=True)
  if n<=13:
   DD=[[w.get(j,0) for j in range(len(tags))] for w in D]
   assert fmpz_mat(DD).rank()==len(tags)-len(W)
  if n>=17:
   open(f'compact{n}-quotient.json','w').write(json.dumps(W,separators=(',',':')))
