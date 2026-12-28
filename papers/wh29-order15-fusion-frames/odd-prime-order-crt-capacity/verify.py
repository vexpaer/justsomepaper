from itertools import product
from math import isqrt
def mm(A,B,m):a,b,c,d=A;e,f,g,h=B;return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
def power(A,p,m):
 x=(1,0,0,1)
 for _ in range(p):x=mm(x,A,m)
 return x
tot=0;count=0
for p,a in [(3,2),(3,3),(5,2),(7,2)]:
 m=p**a;I=(1,0,0,1);nk=nz=0
 for x,y,z in product(range(m),repeat=3):
  # determinant condition x*w = 1+y*z mod m
  rhs=(1+y*z)%m
  if x%p:ws=[rhs*pow(x,-1,m)%m]
  elif x==0:ws=range(m) if rhs==0 else []
  else:
   g=p**min(i for i in range(a) if x//p**i%p)
   if rhs%g:ws=[]
   else:
    v=(rhs//g)*pow(x//g,-1,m//g)%(m//g);ws=range(v,m,m//g)
  for w in ws:
   F=(x,y,z,w);tot+=1
   if F==I or power(F,p,m)!=I:continue
   if x%p==w%p==1 and y%p==z%p==0:
    nk+=1; assert all((u-v)%(p**(a-1))==0 for u,v in zip(F,I))
   else:
    assert p==3 and (x+w+1)%m==0;nz+=1
 assert nk==p**3-1 and nz==(8*3**(2*a-2) if p==3 else 0)
 count+=nk+nz
# exact floor checks via squared inequality (AQ-s <=2sqrt(s))
floors=0
for p in [3,5,7,11,13]:
 for a in range(2,7):
  for sp in [p,p*p]+([3**(2*a-1)] if p==3 else []):
   for B0 in range(1,15,2):
    for B1 in range(1,32,2):
     A=p**a*B0*B1;s=sp*B1*B1
     Q=(s+isqrt(4*s))//A
     if p>=5: assert Q==B1//(p**(a-(1 if sp==p else 2))*B0)
     elif sp==3:assert Q==(B1+1)//(3**(a-1)*B0)
     elif sp==9:assert Q==B1//(3**(a-2)*B0)
     else:assert Q==(3**(a-1)*B1+1)//B0
     floors+=1
print('SL2 matrices',tot,'classified exact-order elements',count,'capacity floor checks',floors)
