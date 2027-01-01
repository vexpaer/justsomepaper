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
for typ in (0,1):
 cases=[]
 for s in range(1,9):
  m=65+s-typ;target=64+s
  for t in range(max(s+1,11-typ),m//2+1):
   a=m-t
   if a>=63 or a+9>=target:continue
   for v in range(8,1+(L[a]+L[t]+t)//t):
    if v+1+D(8,m-v-1)>=target:continue
    if 2*(t-1)>v and m>1+v+v*(v-1)//2 and 2*(v+1)+D(7,m-2*(v+1))>=target:continue
    for b in range(cl(t),min(v,t)):
     h=v-1-b
     if h and 2*t*(2**h-1)>2**h*(m-2*t):continue
     rank=max(min(a,G(9-l,a,v-1)+l)+min(t,G(l,t,b)+9-l) for l in range(1,5))
     if rank<target:cases.append((m,t,v,b,a,target,rank))
 print('typ',typ,'n=',len(cases),'by v',__import__('collections').Counter(c[2] for c in cases));print(cases)
