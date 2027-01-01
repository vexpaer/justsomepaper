from itertools import product
from functools import lru_cache
from math import isqrt, prod
import os
P=int(os.environ.get("PRIME",1000003))
assert P>2 and all(P%d for d in range(2,isqrt(P)+1))
@lru_cache(None)
def partitions(n,k,m=None):
 if k==0:return ((),) if n==0 else ()
 if m is None:m=n
 return tuple((a,)+s for a in range(min(n,m),-1,-1) for s in partitions(n-a,k-1,a))
@lru_cache(None)
def ranklist(sizes):
 v=sum(sizes)
 offs=[0]
 for n in sizes:offs.append(offs[-1]+n)
 faces=[]
 for sel in product(*(range(n+1) for n in sizes)):
  face=0
  for j,a in enumerate(sel):
   if a:face|=1<<(offs[j]+a-1)
  faces.append(face)
 # One explicit integer specialization per domain. Exact scalar elimination modulo a prime.
 seed=20270101
 basis=[];piv=[];dims=[0]
 for k in range(7):
  x=[]
  for j in range(v):
   seed=(seed*6364136223846793005+1)&((1<<64)-1)
   x.append(1+(seed>>32)%(P-1))
  w=[prod(x[j] for j in range(v) if f>>j&1)%P for f in faces]
  for j in range(-1,v):
   z=w[:] if j<0 else [ww if f>>j&1 else 0 for f,ww in zip(faces,w)]
   for r,bb in zip(piv,basis):
    if z[r]:
     u=z[r];z=[(a-u*b)%P for a,b in zip(z,bb)]
   ind=next((r for r,x in enumerate(z) if x),None)
   if ind is not None:
    inv=pow(z[ind],P-2,P);z=[a*inv%P for a in z]
    piv.append(ind);basis.append(z)
  dims.append(len(basis))
 return tuple(dims)
def volume(x):
 return prod(a+1 for a in x)
def main():
 failures=[];checks=0;domains=set();patterns=set();product_exclusions=[]
 for v,Bs in [(9,[(1,1,1,1)]),(8,[b for b in partitions(5,4) if volume(b)>=15])]:
  for bc in Bs:
   for gg in product(*(range(n+1) for n in bc)):
    g=tuple(sorted((x for x in gg if x),reverse=True));l=sum(g);c=len(g)
    G=volume(g)
    if G<3:continue
    for h in partitions(v-l,5-c):
     h=tuple(a for a in h if a)
     H=volume(h);rg=ranklist(g);rh=ranklist(h)
     domains.update([g,h]);patterns.add((g,h))
     for a in range(8):
      for b in range(8-a):
       d=7-a-b
       if rg[a]+b<=G-3 and rh[d]+b<H:
        if (b+d+1)*(a+b+3)>57 and v==8:
         product_exclusions.append((g,h,a,b,d,(b+d+1)*(a+b+3)))
        else:
         failures.append((v,bc,g,h,a,b,d,G,H,rg,rh))
       checks+=1
 print('prime',P,'domains',len(domains),'patterns',len(patterns),'checks',checks,'failures',len(failures),'product exclusions',len(product_exclusions))
 for e in sorted(set(product_exclusions)):print('support product',e)
 assert not failures
 for item in failures[:100]:print(item)
 print('rank tables')
 for j in sorted(domains):print(j,volume(j),ranklist(j))
if __name__=='__main__': main()
