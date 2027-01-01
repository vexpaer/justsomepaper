"""Exact level-sixteen finite reduction through size 136; lower levels pinned through fifteen."""
from functools import lru_cache
from collections import Counter
L=[0]*151
for m in range(2,len(L)):
 L[m]=max(L[m-t]+L[t]+t for t in range(1,m//2+1))
def Q(k,r):
 if k==2:
  if r<8:return 0
  if r in (8,9):return r-7
  d=(r-2)//2;return 2**d-2*d-2
 if k==3:return 0 if r<14 else 2 if r<=15 else 1000
 if k==4:return 0 if r<24 else 8 if r<=25 else 1000
 if 5<=k<=15:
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
from functools import lru_cache
@lru_cache(None)
def graphD(m,v,md):
 vals=[]
 for bc in range(v+1):
  for x in [0]+list(range(3,v+1)):
   if x==0 and bc==0:continue
   if bc==0 and x!=v:continue
   if bc and v-x<bc:continue
   q=0 if bc==0 else (v-x-bc+1)**2//4
   if bc and md>=2 and v-x<2*(md-1)*bc:continue
   for tau in ([0,1] if x>=3 else [0]):
    cap=1+v+q+(2**x-1-x if tau else x*(x-1)//2)
    if cap>=m:vals.append(1+2*v-bc+tau)
 return min(vals,default=m+100)
@lru_cache(None)
def low(k,m,v,md):
 if v==0:return min(m,1)
 if m<v+1 or m>2**v:return m+100
 if k==1:return v+1
 if k>=16 and (v<=7 or m<=129):return m
 if k>=10 and v<=6:return m
 r=G(k,m,v)
 if k==2:r=max(r,graphD(m,v,md))
 if 10<=k<=15 and v>=8:r=max(r,min(m,8*k+1))
 if k==16:r=max(r,min(m,129))
 if k>=5 and 2*(md-1)>v and (md>v or m>1+v+v*(v-1)//2):
  r=max(r,min(m,2*(v+1)+H(k-2,m-2*(v+1))))
 if r>=m:return min(r,m)
 worst=m+100
 for t in range(md,m//2+1):
  a=m-t
  if a<v or v*t>L[a]+L[t]+t:continue
  da=low(k,a,v-1,(t+1)//2)
  if da>a:continue
  g=da+min(k,t)
  if g>=m:worst=min(worst,m);continue
  for b in range(cl(t),min(v,t)):
   h=v-1-b
   if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
   rr=g
   for l in range(1,k):
    da=low(k-l,a,v-1,(t+1)//2)
    db=low(l,t,b,max(1,t-a//2))
    if da>a or db>t:rr=m+100;break
    rr=max(rr,min(a,da+l)+min(t,db+k-l))
   worst=min(worst,rr)
 return max(r,worst)

def main():
 for m in range(137,139):
  out=[]
  for t in range(17,m//2+1):
   a=m-t
   for v in range(8,1+(L[a]+L[t]+t)//t):
    if min(a,129)+min(t,16)>=m:continue
    if v+1+H(15,m-v-1)>=m:continue
    if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+H(14,m-2*(v+1))>=m:continue
    for b in range(cl(t),min(v,t)):
     h=v-1-b
     if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
     r=max(min(a,low(16-l,a,v-1,(t+1)//2)+l)+min(t,low(l,t,b,max(1,t-a//2))+16-l) for l in range(1,16))
     if r<m:out.append((m,t,v,b,a,m-r))
  assert len(out)=={137:22,138:33}[m]
  assert all(v==8 or (m,t,v,b,a)==(138,32,9,5,106) for m,t,v,b,a,d in out)
  print(m,len(out),dict(Counter((v,b)for m,t,v,b,a,d in out)), 'deficits',dict(Counter(d for m,t,v,b,a,d in out)))
  print(out)


if __name__ == "__main__": main()
