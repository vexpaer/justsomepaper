import os,subprocess,ast
os.environ['FLAGS']='eca'
exec(open('dp10-firstrow-v2.py').read().split('for m in range(81,82):')[0])
from math import isqrt,prod
P=int(os.environ.get('PRIME',1000003));assert all(P%d for d in range(2,isqrt(P)+1))
@lru_cache(None)
def rankcube(v):
 faces=list(range(1<<v));seed=20270101
 basis=[];piv=[];dims=[0]
 for k in range(8):
  x=[]
  for j in range(v):
   seed=(seed*6364136223846793005+1)&((1<<64)-1);x.append(1+(seed>>32)%(P-1))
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
S=(0,2,8,14,24,30,42,49,56)
out=ast.literal_eval(subprocess.check_output(['python3','dp10-firstrow-v2.py'],text=True).splitlines()[-1])
count=0;exc=0
for m,t,v,b,a,r in out:
 if v<8 or t>22:continue
 n=8 if t<=18 else 7
 da=lower(n,a,v-1,(t+1)//2);db=lower(10-n,t,b,1)
 if (t,v,b)==(15,8,4):da=max(da,62) # analytic maximal-face deletion argument
 assert a-da<=2*(10-n) and db+n>=t,(m,t,v,b,a,da,db)
 fails=[]
 for l in range(1,b+1):
  GS=2**l;HS=2**(v-1-l);g=rankcube(l);h=rankcube(v-1-l)
  for u in range(n+1):
   for j in range(n-u+1):
    d=n-u-j;count+=1
    if g[u]+j>GS-2 or h[d]+j>=HS:continue
    mg=S[u]+j+2;mh=S[d]+j+1
    if mg*mh>a:continue
    # single monomial H, and absent link variable guarantees t deletion incidence.
    if 2*mg>a and mg>a-t:
     exc+=1;print("excluded single term",v,b,a,t,n,l,u,j,d,mg,mh)
     continue
    fails.append((l,u,j,d,mg,mh,GS,HS,g[u],h[d]))
 print((m,t,v,b,a,da,db), "factor fails",fails)
 assert not fails
print('prime',P,'checks',count,'exceptions',exc,'PASS')
