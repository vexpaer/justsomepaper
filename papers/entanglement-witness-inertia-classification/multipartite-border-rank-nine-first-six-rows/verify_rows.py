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
def lower(k,m,v,md):
 if k==0:return 0
 if v==0:return min(m,1)
 if m<v+1 or m>2**v:return m+100 # impossible
 if k==1:return v+1
 r=G(k,m,v) if k<9 else max(min(m,63),v+1+D(8,m-v-1))
 if k>=5 and 2*(md-1)>v and (md>v or m>1+v+v*(v-1)//2):
  r=max(r, min(m,2*(v+1)+D(k-2,m-2*(v+1))))
 if v==7:
  if k==7 and m<=55 and md>=16:r=max(r,m-4)
  if k==8 and m<=72 and md>=17:r=max(r,m-8)
 if r>=m:return m
 # if full set, prior full cube dimensions? leave as existing base
 worst=m+100
 for t in range(md,m//2+1):
  a=m-t
  if a<v or v*t>L[a]+L[t]+t:continue
  # deletion v-1, lower degree ceil(t/2)
  aa=lower(k,a,v-1,(t+1)//2)
  if aa>a:continue
  g=aa+min(k,t)
  if g>=m:worst=min(worst,m);continue
  for b in range(cl(t),min(v,t)):
   h=v-1-b
   if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
   rr=g
   for l in range(1,k):
    da=lower(k-l,a,v-1,(t+1)//2);db=lower(l,t,b,1)
    if da>a or db>t:rr=m+100;break
    rr=max(rr,min(a,da+l)+min(t,db+k-l))
   worst=min(worst,rr)
 return max(r,worst)
for typ in (0,1):
 cases=[]
 for s in range(1,6):
  m=65+s-typ;target=64+s
  for t in range(max(s+1,11-typ),m//2+1):
   a=m-t
   if a>=63 or a+9>=target:continue
   for v in range(8,1+(L[a]+L[t]+t)//t):
    if v+1+D(8,m-v-1)>=target:continue
    if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+D(7,m-2*(v+1))>=target:continue
    aa=lower(9,a,v-1,(t+1)//2)
    if aa>a or aa+9>=target:continue
    for b in range(cl(t),min(v,t)):
     h=v-1-b
     if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
     rank=max(min(a,lower(9-l,a,v-1,(t+1)//2)+l)+min(t,lower(l,t,b,1)+9-l) for l in range(1,9))
     if rank<target:cases.append((m,t,v,b,a,target,rank))
 print('type',typ,'remaining',len(cases),cases)
 if typ==0: assert cases==[(70,22,8,6,48,69,68)]
 else: assert cases==[(68,14,8,4,54,68,67),(68,21,8,6,47,68,67),(69,14,8,4,55,69,68),(69,15,8,4,54,69,68),(69,15,8,5,54,69,68),(69,21,8,6,48,69,68),(69,22,8,6,47,69,68),(69,22,8,7,47,69,68)]
print(lower.cache_info())
# Numerical values used in exceptional cases; prove via the exact greedy table.
assert G(3,22,6)>=16
assert G(2,14,4)+7>=14
assert G(2,15,4)+7>=15 and G(2,15,5)+7>=15
# Every modular rank failure in the 47-face test is excluded by incidence:
# B is a subideal of A0, so d_I(i)<=2*d_A0(i)+d_A1(i).
for fn,expected in [('ex47-0.log',4),('ex47-1.log',3),('ex47a-0.log',4),('ex47a-1.log',3)]:
 fails=0
 for line in open(fn):
  if line.startswith('FAIL '):
   _,a,b,r=line.split();a,b=int(a),int(b)
   ac=[sum(bool((a>>x&1) and (x>>i&1)) for x in range(64)) for i in range(6)]
   bc=[sum(bool((b>>x&1) and (x>>i&1)) for x in range(64)) for i in range(6)]
   assert min(2*x+y for x,y in zip(ac,bc))<22
   fails+=1
 assert fails==expected
 print(fn,'all',fails,'rank deficiencies violate necessary incidence')
print('All nine exceptional tuples closed by the paper and exact certificates.')
