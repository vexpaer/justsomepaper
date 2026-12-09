"""Stand-alone exact certificates for selected seven-power parameters."""
from fractions import Fraction as Q
from math import lcm, factorial, prod
from pathlib import Path
from itertools import product
import json,gzip,sys
from polyblocks import P,A,mul,cyc,IX,index,probes
def schur(h):
 for i in range(len(h)):
  assert h[i][i]>0
  for j in range(i+1,len(h)):
   for k in range(j,len(h)):
    h[j][k]-=h[i][j]*h[i][k]/h[i][i]
N=7
keys,hist,tags,u=index(N)
assert len(tags)==154
CS=[(v,u[sum(keys[i] for i in v)],factorial(N)//prod(factorial(v.count(i)) for i in range(6))) for v in hist]
ind=[IX[mul(A,p)] for p in P]
def do(file):
 raw=json.loads(gzip.decompress(Path(file).read_bytes()))
 y=Q(raw["y"]);g=1+y
 c=[(g+1)**cyc(p)*y**(3-cyc(p)) for p in P];f=[x-c[j] for x,j in zip(c,ind)]
 T=[Q(0)]*len(tags);U=[Q(0)]*len(tags)
 for t,o,w in CS:
  T[o]+=w*prod(c[i] for i in t);U[o]+=w*prod(f[i] for i in t)
 zero=[Q(0)]*len(tags); probe=probes(N,g)
 for lab,sel,r,K,X,H in raw["gram"]:
  q=len(K);ij=[(i,j) for i in range(q) for j in range(i,q)]
  assert len(ij)==len(H)
  h=list(map(Q,H));m=[[Q(0)]*q for i in range(q)]
  for x,(i,j) in zip(h,ij):m[i][j]=m[j][i]=x
  schur(m)
  K=[[v*g**e for v,e in zip(kr,xr)] for kr,xr in zip(K,X)]
  for oi,M in enumerate(probe(lab,sel,r)):
   B=[[sum(x*y for x,y in zip(kr,row)) for row in M] for kr in K]
   zero[oi]+=sum(x*(1+(i!=j))*sum(w*z for w,z in zip(B[i],K[j])) for x,(i,j) in zip(h,ij))
 assert all(2**28*(g+1)**3*a == g**7*(64*b-(g+1)**3*c)
            for a,b,c in zip(zero,T,U))
 print(f'y={y}: exact all-orbit Gram identity verified')
if __name__=='__main__':
 for a in sys.argv[1:]:do(a)
