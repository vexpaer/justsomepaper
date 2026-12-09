"""Exact evaluator for (D,b,b,2,2) with a 32-sector lift audit."""
import json
from itertools import product
from fractions import Fraction as F
from math import prod
from pathlib import Path
S=list(product((0,1),repeat=3))
G=list(product(range(2),range(2),range(3)))
keys=[(o,*s) for o in (0,1) for s in S]
def orbit(k):return G.index((k[0],k[1],k[2]+k[3]))
groups=[[i for i,k in enumerate(keys) if orbit(k)==j]for j in range(12)]
Cs=[[3,4,5,9,10,11],[4,5,9,10,11],[5,9,10,11],[5,10,11]]
Is=[[1,3,5,6,8,10],[1,3,6,8,10],[1,3,6,8],[1,3,6]]
def solve(A,bs):
 n=len(bs)
 assert len(A)==n and all(len(row)==n for row in A)
 a=[list(map(F,r))+[F(v)]for r,v in zip(A,bs)]
 for j in range(n):
  i=next(i for i in range(j,n)if a[i][j]);a[j],a[i]=a[i],a[j]
  piv=a[j][j];a[j]=[v/piv for v in a[j]]
  for i in range(n):
   if i!=j:
    p=a[i][j]
    if p:a[i]=[x-p*y for x,y in zip(a[i],a[j])]
 return [r[-1]for r in a]
def full(D,b):
 x,z=F(1,b),F(1,D);v=[z,x,x]
 A=[[(1 if j[0] else (-3 if i[0] else 5))*prod((v[h]+2*j[h+1]-1 for h in range(3)if i[h+1]),start=F(1))
     for j in keys]for i in keys]
 w=[prod(1+(2*j[h+1]-1)*v[h]for h in range(3))for j in keys]
 return A,w
def coefficients(D,b):
 A,w=full(D,b)
 B=[[sum(A[i[0]][k]for k in j)/len(j)for j in groups]for i in groups]
 return B,[w[j[0]]for j in groups]
def finite_table():
 data=json.loads(Path(__file__).with_name('finite-2.json').read_text())
 seeds={(D,b):p for D,b,p in data}
 target={(D,b)for b in range(2,6)for D in range(b,4*b*b)}
 assert len(data)==len(seeds)==len(target)==202 and set(seeds)==target
 return seeds
def select(D,b):
 if not D>=b>=2:raise ValueError('expected integers D >= b >= 2')
 x,z=F(1,b),F(1,D)
 t=[x*x/4,x/4,x*(5*x+2)/(8*x+5)]
 if b<6 and z>t[0]:return 'finite',finite_table()[D,b]
 k=sum(z>v for v in t)
 return k+1,(Cs[k],Is[k],Cs[k],Is[k])
def evaluate(D,b):
 label,(Cp,Ip,Cd,Id)=select(D,b)
 A,w=full(D,b)
 for C,I in [(Cp,Ip),(Cd,Id)]:
  assert C and len(C)==len(I) and len(set(C))==len(C) and len(set(I))==len(I)
  assert all(isinstance(j,int)and 1<=j<12 for j in C)
  assert all(isinstance(i,int)and 0<=i<12 for i in I)
 def B(i,j):return sum(A[groups[i][0]][k]for k in groups[j])/len(groups[j])
 p=solve([[B(i,j)for j in Cp]for i in Ip],[-A[groups[i][0]][0]for i in Ip])
 l=solve([[B(i,j)for i in Id]for j in Cd],[w[groups[j][0]]for j in Cd])
 q=[F(0)]*16;q[0]=1
 lam=[F(0)]*16
 for i,c in zip(Id,l):
  for k in groups[i]:lam[k]=c/len(groups[i])
 for j,c in zip(Cp,p):
  for k in groups[j]:q[k]=c/len(groups[j])
 slack=[sum(a*b for a,b in zip(row,q))for row in A]
 r=[w0-sum(a*b for a,b in zip(col,lam))for w0,col in zip(w,zip(*A))]
 assert min(q)>=0 and min(lam)>=0 and min(slack)>=0 and min(r[1:])>=0
 assert sum(a*b for a,b in zip(w,q))==r[0]>0
 # Audit the constructed primal with no pair-or-isotropic reduction:
 # at the last two sites, sector (0,0) carries V, other sectors
 # are mixed with dimension weights (1,3,3,9) restricted to them.
 Q=list(product((0,1),repeat=5));M=[]
 x,z=F(1,b),F(1,D);v=[z,x,x,F(1,2),F(1,2)]
 for s in Q:
  core=S.index(s[:3])
  M.append(4*q[core] if s[3:]==(0,0) else F(4,15)*q[8+core])
 for T in Q:
  assert sum(c*prod(v[i]+2*s[i]-1 for i in range(5) if T[i])for c,s in zip(M,Q))>=0
 assert sum(c*prod(1+v[i]*(2*s[i]-1)for i in range(5))for c,s in zip(M,Q))==r[0]
 h=w[0]/r[0]
 if label!='finite':
  t=[x*x/4,x/4,x*(5*x+2)/(8*x+5)];a=[16*x*x,16*x*(x+1)*(1-2*x),4*x*x*(8*x+5)]
  denom=(x-1)**2*(16*x*x+16*x+5-2*z)+sum(b0*max(z-a0,0) for a0,b0 in zip(t,a))
  assert r[0]==denom
 return label,h
if __name__=='__main__':
 import sys
 assert __debug__
 if sys.argv[1:]==['--verify']:
  for D,b in sorted(finite_table()):
   assert evaluate(D,b)[0]=='finite'
  print('Verified all 202 finite cases in the 32-sector lift.',flush=True)
  done=set()
  for D,b in [(250,7),(100,7),(23,7),(8,7),(16,2),(2,2),(100,5),(10,8),(12,8)]:
   label,h=evaluate(D,b);done.add(label); print(D,b,label,h)
  assert {1,2,3,4,'finite'}<=done
 else:print(evaluate(*map(int,sys.argv[1:])))
