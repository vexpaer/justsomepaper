"""Independent exact frames for the high-h qutrit bound."""
from fractions import Fraction as F
from math import lcm,isqrt
from itertools import product
from verify import K,W,S,H
std=[(1,0,0),(0,1,0),(0,0,1)]
def rot(v,i,j,a,b):
 k=next(k for k in range(3) if k not in (i,j))
 w=[0]*3;w[i]=a*v[i]+b*v[j];w[j]=-b*v[i]+a*v[j];w[k]=isqrt(a*a+b*b)*v[k]
 assert w[k]**2==(a*a+b*b)*v[k]**2
 return tuple(w)
def norm(v):return sum(x*x for x in v)
def evalframe(vs):
 n=len(vs);B=[[F(sum(a*b for a,b in zip(u,v))**2,norm(u)*norm(v)) for v in vs]for u in vs]
 C=[[x-F(i==j) for j,x in enumerate(row)]for i,row in enumerate(B)]
 assert all(sum(row)==3 for row in C)
 p=[F(v[0]**2,norm(v))for v in vs];assert sum(p)==4
 tau=F(3,2)*sum(x*(1-x)for x in p) # Rayleigh deficit for the chosen degenerate E
 if 4-tau<H:return None
 A={i for i,x in enumerate(p)if x>=F(1,2)};assert len(A)==4
 wc=sum(C[i][j]for i in A for j in range(n)if j not in A)
 assert wc<=W
 den=lcm(*(x.denominator for row in C for x in row));X=[[int(x*den)for x in row]for row in C]
 # DP separates paths that have crossed a sign block from those that have not.
 DP={(1<<i,i,False):1 for i in range(n)}
 for _ in range(7):
  T={}
  for (mask,i,cross),val in DP.items():
   for j,z in enumerate(X[i]):
    if mask>>j&1 or not z:continue
    key=mask|1<<j,j,cross or ((i in A)!=(j in A))
    T[key]=T.get(key,0)+val*z
  DP=T
 found=[F(sum(v for (mask,i,c),v in DP.items()if c==flag),den**7) for flag in [False,True]]
 assert found[0]<=368 and found[1]<=K*wc and sum(found)<=S
 return tau,wc,found
if __name__=='__main__':
 count=0
 # Four rational orthonormal bases; vary within the two-dimensional block and
 # cross the one-dimensional block by several exact small rational rotations.
 for j in range(4):
  for k in range(3):
   for cross in [(1,0),(399,40),(899,60),(99,20)]:
    vs=[]
    for i in range(4):
     base=[rot(v,1,2,3,4) if (i+j)%3 else v for v in std]
     if i==k:base=[rot(v,0,1,*cross)for v in base]
     vs+=base
    r=evalframe(vs)
    if r is not None:count+=1
 print("PASS",count,"exact high-spectrum tight frames and separate crossing/noncrossing DP")
