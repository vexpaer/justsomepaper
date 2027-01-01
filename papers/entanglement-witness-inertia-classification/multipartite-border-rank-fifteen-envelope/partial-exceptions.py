from itertools import product
from pathlib import Path
def rank(M,p):
 M=[row[:] for row in M];r=0
 for j in range(len(M[0])):
  i=next((k for k in range(r,len(M)) if M[k][j]%p),None)
  if i is None:continue
  M[r],M[i]=M[i],M[r];iv=pow(M[r][j],-1,p);M[r]=[z*iv%p for z in M[r]]
  for i in range(r+1,len(M)):
   if M[i][j]:q=M[i][j];M[i]=[(x-q*y)%p for x,y in zip(M[i],M[r])]
  r+=1
  if r==len(M):break
 return r
def chart(b,h,p,seed):
 rows=[[] for _ in range(128)]
 for k in range(15):
  x=[]
  for j in range(7):seed=(seed*6364136223846793005+1)%2**64;x.append(1+(seed>>32)%(p-1))
  for f in range(128):
   w=1
   for j in range(7):
    if f>>j&1:w=w*x[j]%p
   rows[f].append(w)
   for j in range(7):
    if k>=h or j>=b:rows[f].append(w if f>>j&1 else 0)
 return rows
counter=0
for tag,P in (("partial-b6h4.log",1000033),("partial2-b6h4.log",1000003)):
 fail=[l for l in Path(tag).read_text().splitlines() if l.startswith('FAIL')]
 M=chart(6,4,P,20270101)
 for l in fail:
  _,a,b,_=l.split(); mask=int(a)+(int(b)<<64);D=[f for f in range(128) if mask>>f&1];n=max(f.bit_length() for f in D)
  for bb in range(7):
   ee=n-bb
   if ee not in (0,1):continue
   active=list(range(bb))+([6] if ee else [])
   if len(active)!=n:continue
   omit={127^sum(1<<active[j] for j in range(n) if f>>j&1) for f in D}
   A=[M[f] for f in range(128) if f not in omit]
   rr=rank(A,P)
   print(tag,a,b,active,'rank',rr)
   assert rr==96
   counter+=1
print('rescued',counter)
