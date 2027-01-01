"""Exact initial-band certificate for rank fourteen; uses prior level 2--13 envelopes and first rows."""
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
 if 5<=k<=14:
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
 if k>=10 and v<=6:return m
 r=G(k,m,v)
 if k==2:r=max(r,graphD(m,v,md))
 if k>=10 and v>=8:r=max(r,min(m,8*k+1))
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
for m0 in (129,128):
 out=[]
 for s in range(15):
  m=m0+s;target=121+s
  for t in range(s+1,m//2+1):
   a=m-t
   for v in range(8,1+(L[a]+L[t]+t)//t):
    if min(a,120)+min(t,15)>=target:continue
    if v+1+H(14,m-v-1)>=target:continue
    if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+H(13,m-2*(v+1))>=target:continue
    for b in range(cl(t),min(v,t)):
     h=v-1-b
     if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
     r=max(min(a,low(15-l,a,v-1,(t+1)//2)+l)+min(t,low(l,t,b,max(1,t-a//2))+15-l) for l in range(1,15))
     if r<target:out.append((m,t,v,b,a,target,r))
 print(m0,len(out),dict(Counter((v,b) for m,t,v,b,a,q,r in out)))
 assert len(out)==(144 if m0==129 else 157)
 A=out; C=Counter()

 for m,t,v,b,a,target,r in A:
  assert v==8
  u=target-(a+15); h=(u+b-1)//b
  assert u>0 and 15+b*h<=t
  if b==5:
   assert 1<=h<=2 and (h==1 or t>=28)
   C['partial 5-base']+=1
  elif b==6:
   assert 1<=h<=5
   if h==2 and t<=33:
    bh=(u+4)//5; assert bh<=3 and 15+5*bh<=t-1 and (bh<3 or t-1>=29)
    C['two jets or reduce isolated vertex']+=1
   elif h==5:
    assert t==47 and a>=94
    C['5+5+5 corners']+=1
   else:
    assert (h<=2) or (h==3 and t>=35) or (h==4 and t>=37)
    C['partial 6-base']+=1
  else:
   assert b==7
   if m0==128:
    assert a>72; C['color capacity']+=1;continue
   assert 2<=h<=6
   if h==2:
    assert 31<=t<=37 and a>=105
    # if graph has one isolate, drop it; if two isolates or an edge component, drop both.
    k6=(u+5)//6
    assert k6<=3 and 15+6*k6<=t-1 and (k6<3 or t-1>=35)
    if t<=35:
     k5=(u+4)//5
     assert k5<=3 and 15+5*k5<=t-3 and (k5<3 or t-3>=29)
    C['7-base 2 jets or small component projection']+=1
   elif h==3:
    assert 38<=t<=44 and a>=97
    # low-incidence vertex c<=2, drop one
    k6=(u+5)//6
    assert 3<=k6<=4 and 15+6*k6<=t-2 and (k6<4 or t-2>=37)
    C['7-base 3 jets or drop low-incidence vertex']+=1
   elif h==4:
    assert 45<=t<=51 and a>=91
    if t-a//2<4:
     k6=(u+5)//6
     if k6<=4:assert 15+6*k6<=t-3 and t-3>=37
     else:assert k6==5 and t-3>=45 and a>=90
    C['7-base 4 jets or reduce/corners']+=1
   elif h==5:
    assert 52<=t<=58 and a>=85
    C['7-base 5 jets']+=1
   else:
    assert t in (59,60) and a in (83,84)
    C['7-base 6 jets via low-rank sublemma']+=1
 print(m0,dict(C))
for K,lo,hi in ((6,59,60),):
 for m in range(lo,hi+1):
  md=m-(143-m)//2
  out=[]
  for t in range(md,m//2+1):
   a=m-t;v=7
   if a<v or v*t>L[a]+L[t]+t:continue
   for b in range(cl(t),min(v,t)):
    h=v-1-b
    if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
    rr=max(min(a,low(K-l,a,v-1,(t+1)//2)+l)+min(t,low(l,t,b,max(1,t-a//2))+K-l) for l in range(1,K))
    if rr<8*K:out.append((m,t,b,a,max(1,t-a//2),rr))
  print("auxiliary",K,m,md,len(out),out)
  assert len(out)==(3 if m==59 else 2)
  for mm,t,b,a,md0,rr in out: assert b==5 and 17<=t<=20 and 40<=a<=42 and rr==47
