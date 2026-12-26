from functools import cache
from itertools import combinations
def value(B,d,opening=False):
 B=tuple(B); n=len(B)
 sums=[0]*(1<<n); mx=[0]*(1<<n)
 for m in range(1,1<<n):
  l=m&-m; i=l.bit_length()-1
  sums[m]=sums[m^l]+B[i];mx[m]=max(mx[m^l],B[i])
 @cache
 def V(m,g):
  if not m:return -g
  if sums[m]<g:return sums[m]-g
  best=-10**10; C=m
  while C:
   s=sums[C]
   if (g==0 and C&(C-1)==0) or (g>0 and s>=g and s-mx[C]<g):
    best=max(best,-V(m^C,s-g))
   C=(C-1)&m
  return best
 M=(1<<n)-1
 ans=V(M,d)
 return (ans,-V(M^(1<<(n-1)),B[-1])) if opening else ans
count=0; improved=0; outside=0
for a in range(13,46):
 for b in range(a+2,min(a+10,(3*a-1)//2-3)):
  for c in range(b+2,min(b+10,(3*a-1)//2-1)):
   for e in range(c+2,min(c+10,(3*a-1)//2+1)):
    x=(a,a+1,b,b+1,c,c+1,e,e+1)
    assert value(x,0,True)==(0,0),(x,value(x,0,True))
    count+=1;improved+=4*a<3*e
    outside+=a<=2*(c+e-a-b)
print('whole-turn checks',count,'strictly stronger than v34',improved,'outside previous translation threshold',outside)
for x,d,v in [((5,6,7,8,10),10,2),((1000,1003,1004,1009,1012,1013),8,1),((1000,1001,1004,1009,1012,1013),4,1),((2,3,4,5),2,2)]:
 assert value(x,d)==v
print('4 exact obstruction values PASS')
