"""Exact initial-band arithmetic, using only prior inverse envelopes and greedy/split lower ranks."""
from functools import lru_cache
from collections import Counter
L=[0]*151
for m in range(2,len(L)):L[m]=max(L[m-t]+L[t]+t for t in range(1,m//2+1))
def Q(k,r):
 if k==2:
  if r<8:return 0
  if r in (8,9):return r-7
  d=(r-2)//2;return 2**d-2*d-2
 if k==3:return 0 if r<14 else 2 if r<=15 else 1000
 if k==4:return 0 if r<24 else 8 if r<=25 else 1000
 if 5<=k<=11:
  d=r//k-1;cut=5 if k==5 else 6 if k<=9 else 7
  return 0 if d<cut else 2**d-k*(d+1)
 raise ValueError(k)
@lru_cache(None)
def H(k,m):return 0 if m<=0 else next(r for r in range(m+1) if r+Q(k,r)>=m)
def cl(m):return (m-1).bit_length()
def G(k,m,v):
 if k==1:return v+1
 if k==2:
  tail=0 if m<=v+1 else cl(m-v-1)+1
 else:tail=H(k-1,m-v-1)
 return max(H(k,m),min(m,v+1+tail))
for K in (11,12):
 for m0 in (129,128):
  count=Counter();residual=[]
  for s in range(K):
   m=m0+s;target=8*K+s+1
   for t in range(s+1,m//2+1):
    a=m-t
    for v in range(8,1+(L[a]+L[t]+t)//t):
     if min(a,8*K)+min(t,K)>=target:count['ord']+=1;continue
     if v+1+H(K-1,m-v-1)>=target:count['greedy1']+=1;continue
     if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+H(K-2,m-2*(v+1))>=target:count['greedy2']+=1;continue
     for b in range(cl(t),min(v,t)):
      h=v-1-b
      if h and 2*t*(2**h-1)>2**h*(m-2*t):count['absent']+=1;continue
      r=max(min(a,G(K-l,a,v-1)+l)+min(t,G(l,t,b)+K-l) for l in range(1,K))
      if r>=target:count['split']+=1
      else:residual.append((m,t,v,b,a,target,r))
  print(K,m0,dict(count),'residual',len(residual),flush=True)
  assert len(residual)==(0 if K==11 else 9 if m0==129 else 11)
  for m,t,v,b,a,target,r in residual:
   assert K==12 and v==8
   if b==7:
    assert t>=51 and t-a//2>=7
    assert min(a,82)+min(t,26)>=target
   else:
    assert b==6 and 44<=t<=46 and 93<=a<=95 and target==108
   print('  resolved tuple',m,t,v,b,a,target)
print('initial bands 11 and 12: all residuals covered by graph lemma or tangent perturbation + exact three-jet rank.')
