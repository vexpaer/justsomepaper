"""Check polynomial continuation from small local contractions and endpoint data."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb,prod,factorial
import json,gzip,sys
from flint import fmpz_mat
import numpy as np
from polyblocks_fast import P,A,B,I,IX,inv,mul,cyc,probes,index

def V(r,y):
 t=y+2;c=cyc(r)
 return 2*(t-2*y)+(-1)**(3-c)*(t+y)*(t+2*y)+2*{3:2,2:0,1:-1}[c]*(t+2*y)*(t-2*y)
def make_local(y):
 g=1+y;E=((2,0),(-1,1),(-1,-1))
 reg0=tuple([[g]] for _ in P)
 reg1=tuple([[g*(-1)**(3-cyc(p))]] for p in P)
 reg2=tuple([[g*sum(E[p[k]][i]*E[k][j] for k in range(3)) for j in range(2)] for i in range(2)] for p in P)
 A0=([[g]],[[g]],[[0]],[[0]],[[0]],[[0]])
 A1=([[g]],[[-g]],[[0]],[[0]],[[0]],[[0]])
 A2=([[y,0],[0,g*y]],[[y,0],[0,-g*y]],[[g,g],[g,g]],[[g,-g],[g,-g]],[[g,g],[-g,-g]],[[g,-g],[-g,g]])
 CA=(A0,A1,A2)
 CR=(reg0,reg1,reg2)
 CB=tuple(tuple(c[IX[mul(A,mul(p,A))]] for p in P) for c in CA)
 return {'reg':CR,'A':CA,'B':CB}

def local_checks():
 # Degree at most six for such local contractions; check at seven
 # exact points. Tests give either zero or a positive scalar times a
 # single rank-one block with the stated dependence on g.
 for y in range(10):
  g=1+y;t=y+2;G=make_local(y)
  vp=[[V(mul(inv(p),q),y) for q in P] for p in P]
  c=np.array([t**cyc(p)*y**(3-cyc(p)) for p in P],dtype=object)
  f=np.array([v-c[IX[mul(A,p)]] for p,v in zip(P,c)],dtype=object)
  Vp=np.array(vp,dtype=object);z=Vp[:,0]+Vp[:,1]
  assert t*(f@Vp@f)==4*(c@Vp@c)
  assert f@z==c@z
  for lab,C in G.items():
   for i in range(3):
    for j in range(i,3):
     F=sum(vp[k][s]*np.kron(C[i][k],C[j][s]) for k in range(6) for s in range(6))
     if i!=j:
      assert not np.any(F)
     elif lab in ('A','B'):
      if i==0:assert F.tolist()==[[24*(2-y)*g**3]]
      if i==1:assert F.tolist()==[[24*g*g*(3*y+2)]]
      if i==2:
       w=np.array([1,0,0,g])
       assert np.array_equal(F,24*(2-y)*g*(3*y+2)*np.outer(w,w))
     elif i==2:
      # Orthogonality with the chosen standard basis; it is the
      # same fixed vector for all y up to a polynomial scalar.
      w=np.array([3,0,0,1])
      assert np.array_equal(F,72*(2-y)*g*g*(3*y+2)*np.outer(w,w))
     elif i==0:assert F.tolist()==[[72*(2-y)*g*g]]
     else:assert F.tolist()==[[72*g**3*(3*y+2)]]
    S=sum(z[k]*np.array(C[i][k],dtype=object) for k in range(6))
    if lab=='A':
     expect=[[24*(2-y)*g*g]] if i==0 else np.zeros_like(S)
    elif lab=='B':
     if i==0:expect=[[6*(2-y)*g*(y+2)]]
     elif i==1:expect=[[6*(2-y)*g*(3*y+2)]]
     else:
      u=np.array([1,-g]);expect=6*(2-y)*(3*y+2)*np.outer(u,u)
    else:
     if i==0:expect=[[24*(2-y)*g]]
     elif i==1:expect=[[0]]
     else:expect=[[72*(2-y)*g*(3*y+2),0],[0,0]]
    assert np.array_equal(S,expect),(lab,i,y,S,expect)
 print('Exact local two-site and singleton identities verified.',flush=True)

def double_fact(k):return prod(range(k,0,-2))
def w0(p,n):
 m=[p.count(j) for j in range(6)]
 if n%2==0:
  if any(x%2 for x in m):return 0
  return prod(double_fact(x-1) for x in m)
 odd=[i for i,k in enumerate(m) if k%2]
 if len(odd)!=1 or odd[0] not in (0,1):return 0
 i=odd[0];s=m[i];m[i]-=1
 return s*prod(double_fact(x-1) for x in m)

def group_scale(l,sel,r,K,X,n):
 # The partition of matching edges by local labels is forced; hence
 # the products of the scalar pair/singleton factors are common to
 # all terms of the compressed block. If no matching survives, this
 # whole face is identically zero for all y.
 odd=[i for i in range(3) if sel.count(i)%2]
 assert all(e>=0 for row in X for e in row)
 if len(odd)!=n%2:return
 if odd:
  if l=='A' and odd[0]!=0:return
  if l=='reg' and odd[0]==1:return
 for kr,ex in zip(K,X,strict=True):
  if l=='reg':
   assert len({u for k,u in zip(kr,ex) if k})<=1
  elif l=='B' and odd==[2]:
   assert len({u+(r+j+1)//2 for j,(k,u) in enumerate(zip(kr,ex)) if k})<=1
  else:
   # There are only even weights in a pairing over the standard
   # two-dimensional factor. The r exterior factors contribute r.
   assert len({2*u+j for j,(k,u) in enumerate(zip(kr,ex)) if k and (r+j)%2==0})<=1

def rank_check(A,p,goal):
 R=np.array(A%p,dtype=np.int64)
 r=0
 for j in range(R.shape[1]):
  s=next((i for i in range(r,R.shape[0]) if R[i,j]),None)
  if s is None:continue
  R[[s,r]]=R[[r,s]]
  a=pow(int(R[r,j]),-1,p)
  fac=R[r+1:,j]*a%p
  R[r+1:,j:]=(R[r+1:,j:]-fac[:,None]*R[r,j:])%p
  r+=1
  if r>=goal:break
 assert r==goal,(r,goal)

if __name__=='__main__':
 local_checks()
 if len(sys.argv)==1:sys.exit(0)
 n=int(sys.argv[1]);cert=json.load(gzip.open(sys.argv[2]));assert cert['y']=='0'
 _,_,tags,_=index(n,n%2==0)
 w=np.array([w0(o,n) for o in tags],dtype=object);assert w[0]!=0
 groups=cert['gram']; get=probes(n,1,1,n%2==0)
 A0=[]
 for lab,sel,r,K,X,H in groups:
  group_scale(lab,sel,r,K,X,n)
  C=np.array(get(lab,sel,r),dtype=object)
  K=np.array(K,dtype=object)
  M=np.sum(w[:,None,None]*C,axis=0)
  assert not np.any(K@M)
  B=K@C@K.T;i,j=np.triu_indices(len(K));A0.append(B[:,i,j]*(1+(i!=j)))
 rank_check(np.hstack(A0),1000003,len(tags)-1)
 print(f'{n}-copy polynomial compatibility structurally verified; endpoint rank {len(tags)-1}.')
