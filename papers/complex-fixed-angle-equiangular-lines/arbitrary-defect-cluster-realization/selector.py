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

