from math import ceil
L=[0]*90
for m in range(2,len(L)):L[m]=max(L[m-b]+L[b]+b for b in range(1,m//2+1))
def Q(k,r):
 if k==2:
  if r<8:return 0
  if r in (8,9):return r-7
  d=(r-2)//2;return 2**d-2*d-2
 if k in (5,6,7,8):
  d=r//k-1;return 0 if d<(5 if k==5 else 6) else 2**d-k*(d+1)
 if k==3:return 0 if r<14 else 2 if r<=15 else 1000
 if k==4:return 0 if r<24 else 8 if r<=25 else 1000
def D(k,m):return 0 if m<=0 else next(r for r in range(m+1) if r+Q(k,r)>=m)
def cl(n):return (n-1).bit_length()
def G(k,m,v):
 if k==1:return v+1
 u=m-v-1
 tail=0 if u<=0 else (cl(u)+1 if k==2 else D(k-1,u))
 return max(D(k,m),min(m,v+1+tail))
from functools import lru_cache
from functools import reduce


@lru_cache(None)
def graphD(m,v,md):
 vals=[]
 for b in range(v+1):
  for x in [0]+list(range(3,v+1)):
   if x==0 and b==0:continue
   if b==0 and x!=v:continue
   if b and v-x<b:continue
   q=0 if b==0 else (v-x-b+1)**2//4
   # if minimum degree md, every bip component needs >=2(md-1) vertices (unless md=1).
   if b and md>=2 and v-x<2*(md-1)*b:continue
   for tau in ([0,1] if x>=3 else [0]):
    cap=1+v+q+(2**x-1-x if tau else x*(x-1)//2)
    if cap>=m:vals.append(1+2*v-b+tau)
 return min(vals,default=m+100)
@lru_cache(None)
def lower(k,m,v,md,mode=False):
 if k==0:return 0
 if v==0:return min(m,1)
 if m<v+1 or m>2**v:return m+100 # impossible
 if k==1:return v+1
 if k==2:return max(G(k,m,v),graphD(m,v,md))
 r=G(k,m,v) if k<9 else max(min(m,63),v+1+D(8,m-v-1))
 if k>=5 and 2*(md-1)>v and (md>v or m>1+v+v*(v-1)//2):
  r=max(r, min(m,2*(v+1)+D(k-2,m-2*(v+1))))
 if mode and k in (7,8,9):r=max(r,min(m,7*k+1))
 if v==7:
  if k==7 and m<=55 and md>=16:r=max(r,m-4)
  if k==8 and m<=72 and md>=17:r=max(r,m-8)
  if mode and k==8 and m<=62:r=m
  if mode and k==7 and m<=58:r=max(r,m-2)
  if k==6 and m<=50 and md>=10:r=max(r,m-3)
  if k==5 and m<=42 and md>=7:r=max(r,m-4)
  if k==5 and m<=44 and md>=7:r=max(r,m-5)
  if k==6 and 50<m<=52 and md>=m-40:r=max(r,47)
  if k==7 and m<=56 and md>=8:r=max(r,m-1)
  if k==8 and m<=62 and md>=6:r=m
  if k==7 and m<=58 and md>=7:r=max(r,m-2)
 if r>=m:return m
 # if full set, prior full cube dimensions? leave as existing base
 worst=m+100
 for t in range(md,m//2+1):
  a=m-t
  if a<v or v*t>L[a]+L[t]+t:continue
  # deletion v-1, lower degree ceil(t/2)
  aa=lower(k,a,v-1,(t+1)//2,mode)
  if aa>a:continue
  g=aa+min(k,t)
  if g>=m:worst=min(worst,m);continue
  for b in range(cl(t),min(v,t)):
   h=v-1-b
   if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
   rr=g
   for l in range(1,k):
    da=lower(k-l,a,v-1,(t+1)//2,mode);db=lower(l,t,b,1,mode)
    if da>a or db>t:rr=m+100;break
    rr=max(rr,min(a,da+l)+min(t,db+k-l))
   worst=min(worst,rr)
 return max(r,worst)
for typ in (0,1):
 cases=[]
 for s in range(1,9 if typ==0 else 7):
  m=65+s-typ;target=64+s
  for t in range(max(s+1,11-typ),m//2+1):
   a=m-t
   if a>=63 or a+9>=target:continue
   for v in range(8,1+(L[a]+L[t]+t)//t):
    if v+1+D(8,m-v-1)>=target:continue
    if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+D(7,m-2*(v+1))>=target:continue
    aa=lower(9,a,v-1,(t+1)//2,bool(typ))
    if aa>a or aa+9>=target:continue
    for b in range(cl(t),min(v,t)):
     h=v-1-b
     if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
     rank=max(min(a,lower(9-l,a,v-1,(t+1)//2,bool(typ))+l)+min(t,lower(l,t,b,1,bool(typ))+9-l) for l in range(1,9))
     if rank<target:cases.append((m,t,v,b,a,target,rank))
 assert not cases, (typ,cases)
 print('type',typ,'all finite cases closed')
print(lower.cache_info())
