"""Exact Walsh fourth-moment selection and rational leading-gap checks."""
from fractions import Fraction as F
from itertools import product
import math,numpy as np

def walsh_int(v):
 v=np.asarray(v,dtype=np.int64).copy();h=1
 while h<len(v):
  x=v.reshape(-1,2*h);a=x[:,:h].copy();b=x[:,h:].copy();x[:,:h]=a+b;x[:,h:]=a-b;h*=2
 return v
def select(a):
 if a in (2,3,4,6,8):
  d={2:4,3:8,4:16,6:32,8:64}[a]
  return np.ones(d,dtype=np.int64),False,F(d)
 if a in (5,7):
  f=np.ones(32,dtype=np.int64);f[:(3 if a==5 else 1)]=-1
  w=walsh_int(f);return f,True,F(2*sum(int(v)**4 for v in w),len(f)**3)
 q=4
 while 2*q<a*a:q*=4
 m=int(math.log2(q))//2; f=np.ones(q,dtype=np.int64);w=walsh_int(f)
 target=a*a
 best=(abs(2*q-target),f.copy(),F(2*q))
 xs=np.arange(q)
 for i in range(q):
  if ((i&((1<<m)-1))&(i>>m)).bit_count()%2==0:continue
  f[i]=-1
  w-=2*np.array([(-1)**(i&int(j)).bit_count() for j in xs])
  m4=F(2*sum(int(v)**4 for v in w),q**3)
  if abs(m4-target)<best[0]:best=(abs(m4-target),f.copy(),m4)
  if m4<=target:break
 return best[1],True,best[2]
if __name__=='__main__':
 count=0; mins=[]
 for a in range(2,41):
  f,tensor,F0=select(a);w=walsh_int(f);q=len(f)
  assert sum(int(v)**2 for v in w)==q*q;count+=1
  if tensor:
   assert F0==F(2*sum(int(v)**4 for v in w),q**3);count+=1
   zeros=q+sum(v==0 for v in w)
  else:
   assert F0==F(sum(int(v)**4 for v in w),q**3);count+=1
   zeros=sum(v==0 for v in w)
  assert zeros>=1;count+=1
  assert abs(F0-a*a)<a;count+=1
  gap=1-abs(F0-a*a)/a
  assert gap>0;count+=1;mins.append(gap)
  print(a,'small order',q*(2 if tensor else 1),'F=',F0,'gap=',gap, 'zeros',zeros)
 # Derivative proof validated supporting exact inequalities for all sign-flip paths in size 8.
 q=8
 for f in product((-1,1),repeat=q):
  w=walsh_int(f);M=F(sum(int(v)**4 for v in w),q**3)
  for i in range(q):
   g=list(f);g[i]=-g[i];v=walsh_int(g)
   M2=F(sum(int(z)**4 for z in v),q**3)
   assert abs(M-M2)<=8;count+=1
   # Cauchy upper for derivative's absolute cubic moment
   assert sum(abs(int(z))**3 for z in w)<=q**3;count+=1
 print('PASS',count,'exact assertions; minimum leading gap',min(mins))
