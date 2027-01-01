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
 if 5<=k<=13:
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
 for s in range(14):
  m=m0+s;target=113+s
  for t in range(s+1,m//2+1):
   a=m-t
   for v in range(8,1+(L[a]+L[t]+t)//t):
    if min(a,112)+min(t,14)>=target:continue
    if v+1+H(13,m-v-1)>=target:continue
    if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+H(12,m-2*(v+1))>=target:continue
    for b in range(cl(t),min(v,t)):
     h=v-1-b
     if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
     r=max(min(a,low(14-l,a,v-1,(t+1)//2)+l)+min(t,low(l,t,b,max(1,t-a//2))+14-l) for l in range(1,14))
     if r<target:out.append((m,t,v,b,a,target,r))
 print(m0,len(out),dict(Counter((v,b) for m,t,v,b,a,q,r in out)))
 assert len(out)==(58 if m0==129 else 65)
 cases=out; C=Counter()

 for m,t,v,b,a,target,r in cases:
  assert v==8
  needed=target-(a+14)
  if b==5:
   assert 30<=t<=32 and 108<=a<=111
   # 3 full five-variable jets + remaining 11 value constraints use 29 rows
   C['five-base perturbation']+=1
  elif b==6:
   if t>=44:
    # 5/5/4 samples for F,G,H; |G|,|H|>=t; |F|>=ceil(a/2)
    assert t<=47 and a>=93
    C['three-layer corners']+=1
   elif t<=33:
    # 2 full jets suffice if no isolate, otherwise five-base argument on B0
    assert a>=108
    C['small link two jets or isolate five-base']+=1
   else:
    # t=34..43 no isolate; choose s samples, lower projection rank and add only needed samples
    options=[]
    for s in (1,2,3):
     rank=min(a,112-7*s)
     projected=max(0,6*s+rank-a)
     h=s+max(0,needed-projected)
     if h<=4 and 14+6*h<=t and (h<=2 or t>=35) and (h<=3 or t>=37):options.append((h,s,projected))
    assert options,(m,t,a,target,needed)
    C['six-base partial perturbation']+=1
  else:
   assert b==7 and a>=83
   if m0==128:
    assert a>72
    C['color capacity']+=1
   elif t>=51:
    # choose 4 samples, deletion 10 full jets +4 values rank84; enough
    assert t<=55 and a>=84 and 14+7*4<=t
    C['seven-base four jets']+=1
   elif t>=41:
    assert t<=50 and a>=91
    # when md>=3, rank3 full; if md<=2, choose w of incidence 1 or2,
    # F+G=a, F>=G>=Hsize=t-md; H>=39; choose f+g=10,h=4.
    for md in (1,2):
     if md<t-a//2:continue
     Hsize=t-md
     assert Hsize>=38
     for Gsize in range(Hsize,a//2+1):
      Fsize=a-Gsize
      assert (Fsize-14)//6+(Gsize-14)//6>=10,(a,t,md,Fsize,Gsize)
    C['seven-base three jets or corner capacities']+=1
   else:
    assert 38<=t<=40 and a>=102
    # non-isolate rank2; if isolate H=t-1; select h=3 for H37 or h=4 otherwise
    Hsize=t-1; h=min(4,(Hsize-14)//6); assert h>=3
    for Gsize in range(Hsize,a//2+1):
     Fsize=a-Gsize
     assert (Fsize-14)//6+(Gsize-14)//6>=14-h
    C['seven-base two jets or isolate corners']+=1
 print(m0,len(cases),dict(C))
