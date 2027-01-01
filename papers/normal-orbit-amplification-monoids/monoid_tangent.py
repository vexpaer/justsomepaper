from itertools import combinations
from fractions import Fraction
sets=cells=cols=0
for r in range(1,5):
 for ks in combinations(range(2,13),r):
  P=100*max(ks)
  alpha=(1,P,P**2);beta=(P**3,P**4,1+P+P**2-P**3-P**4)
  cycles=[]
  for k in ks:
   aa=[alpha[i//k] for i in range(3*k)];bb=[beta[i//k] for i in range(3*k)]
   y=[0]
   for a,b in zip(aa[:-1],bb[:-1]):y.append(y[-1]+b-a)
   x=[a-v for a,v in zip(aa,y)];cycles.append((x,y,aa,bb))
  M=max(abs(v) for x,y,aa,bb in cycles for v in x+y)
  D=10*(1+M+max(map(abs,alpha+beta)))
  labelset=set(alpha+beta); X=[];Y=[]
  for j,(x,y,aa,bb) in enumerate(cycles,1):
   x=[v-j*D for v in x];y=[v+j*D for v in y]; off=len(X)
   X.extend(x);Y.extend(y)
   # unique tangent column on the first X row. Difference in reduced Gram
   # derivative, positive common factor 2*kappa/b1 suppressed.
   c0=-aa[0];c1=-bb[0];v0=y[0]**2+c0**2;v1=y[1]**2+c1**2
   assert v0!=v1,(ks,j)
   assert v0-v1==2*(y[0]-y[1])*(y[0]+y[1]+x[0])
   cols+=1
  assert len(X)==len(set(X))==len(Y)==len(set(Y))
  expected=set();o=0
  for k in ks:
   for i in range(3*k):expected.add((o+i,o+i));expected.add((o+i,o+(i+1)%(3*k)))
   o+=3*k
  found={(i,j) for i,a in enumerate(X) for j,b in enumerate(Y) if a+b in labelset}
  assert expected==found,(ks,expected^found)
  cells+=len(X)*len(Y);sets+=1
print('generator sets',sets,'cells',cells,'independent nonzero tangent columns',cols)
