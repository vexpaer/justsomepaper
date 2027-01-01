exec(open('cases9.py').read().split('for typ in (0,1):')[0])
from functools import lru_cache
from functools import reduce
import os
flags=os.environ.get('FLAGS','')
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
 if k>=10 and v<=6:return m
 if k==2:return max(G(k,m,v),graphD(m,v,md))
 if k<9:r=G(k,m,v)
 elif k==9:
  # Full unrestricted rank-nine envelope from the pinned preceding proof.
  d=next(q for q in range(m+1) if q+(0 if q<63 else 2**(q//9-1)-9*(q//9))>=m)
  r=max(d,v+1+D(8,m-v-1))
 else:
  d9=next(q for q in range(m-v) if q+(0 if q<63 else 2**(q//9-1)-9*(q//9))>=m-v-1)
  r=max(min(m,74),v+1+d9)
 if k>=5 and 2*(md-1)>v and (md>v or m>1+v+v*(v-1)//2):
  r=max(r, min(m,2*(v+1)+D(k-2,m-2*(v+1))))
 if mode and k in (7,8,9):r=max(r,min(m,7*k+1))
 if v==7:
  if k==8 and m>=62 and md>=m-56:r=max(r,62)
  if k==7 and m>=58 and md>=m-51:r=max(r,56)
  if k==7 and m<=55 and md>=16:r=max(r,m-4)
  if k==8 and m<=72 and md>=17:r=max(r,m-8)
  if mode and k==8 and m<=62:r=m
  if mode and k==7 and m<=58:r=max(r,m-2)
  if mode and k==6 and m<=48 and md>=5:r=max(r,m-2)
  if mode and k==6 and m<=45 and md>=7:r=max(r,m-1)
  if k==6 and m<=50 and md>=10:r=max(r,m-3)
  if k==5 and m<=42 and md>=7:r=max(r,m-4)
  if k==5 and m<=44 and md>=7:r=max(r,m-4)
  if k==6 and 50<m<=52 and md>=m-40:r=max(r,47)
  if 'e' in flags and k==7 and m<=56 and md>=8:r=max(r,m-1)
  if 'a' in flags and k==8 and m<=62 and md>=6:r=m
  if 'b' in flags and k==7 and m<=56 and md>=8:r=m
  if 'c' in flags and k==7 and m<=58 and md>=7:r=max(r,m-2)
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

for m in range(81,82):
 out=[]
 for t in range(11,m//2+1):
  a=m-t
  for v in range(7,1+(L[a]+L[t]+t)//t):
   for b in range(cl(t),min(v,t)):
    h=v-1-b
    if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
    if 2*(t-1)>v and (t>v or m>1+v+v*(v-1)//2) and 2*(v+1)+D(8,m-2*(v+1))>=m:continue
    rr=max(min(a,lower(10-l,a,v-1,(t+1)//2,False)+l)+min(t,lower(l,t,b,1,False)+10-l) for l in range(1,10))
    if rr<m:out.append((m,t,v,b,a,rr))
 print(m,len(out),__import__('collections').Counter(x[2] for x in out));print(out)
