# Exact sign-convolution witness for m=1..6; analytic proof for all m in paper.
from math import isqrt
def fwht(v):
 v=v.copy();h=1
 while h<len(v):
  for i in range(0,len(v),2*h):
   for j in range(i,i+h):
    x,y=v[j],v[j+h];v[j],v[j+h]=x+y,x-y
  h*=2
 return v
N=0
for m in range(1,7):
 n=1<<m;L=n*n
 v=[(-1)**((a&b).bit_count()) for a in range(n) for b in range(n)]
 assert sum(v)==n;assert all(abs(w)==n for w in fwht(v))
 flips=[i for i,x in enumerate(v) if x==1][:n//2]
 for i in flips:v[i]=-1
 assert sum(v)==0;assert max(map(abs,fwht(v)))<=2*n
 d=v[0];v[0]=0
 assert sum(v)==-d and max(map(abs,fwht(v)))<=2*n+1
 assert all(x*x==1 for x in v[1:])
 N+=L
print('balanced convolution sign entries exactly checked',N)
