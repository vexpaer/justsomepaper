"""Exact extremal odd-diagonal quadratic and witness constants."""
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from math import comb
Z=[tuple((-1)**((x>>j)&1) for j in range(4)) for x in range(16)]
def dot(x,y):return sum(a*b for a,b in zip(Z[x],Z[y]))
def val(S):return sum(4*dot(x,y) for x,y in combinations(S,2))
def good(S):return all(x^15 not in S for x in S)
cnt=Counter();best=0;m=0
for n in range(6):
 for S in combinations(range(16),n):
  if not good(S):continue
  v=val(S);best=max(best,v);cnt['vertices']+=1;assert v<=34
for S in combinations(range(16),4):
 if not good(S):continue
 for x,y in combinations([v for v in range(16) if v not in S and v^15 not in S],2):
  if dot(x,y)!=2:continue
  c=val(S)+4*sum(dot(v,y) for v in S)
  b=4*sum(dot(v,x)-dot(v,y) for v in S)+8
  a=-8
  cand=[F(0),F(1)]
  if 0<F(-b,2*a)<1:cand.append(F(-b,2*a))
  for t in cand:
   v=a*t*t+b*t+c;best=max(best,v);cnt['quadratic_points']+=1;assert v<=34
   if v==34:m+=1
assert best==34 and m==192 and cnt=={'vertices':3489,'quadratic_points':18240}
# Independent cube bounds for aligned A1 and magnetization prefixes.
M=0
for S in combinations(range(16),5):
 a=sorted((abs(sum(Z[v][j] for v in S)) for j in range(4)),reverse=True)
 assert all(sum(a[:i])<=cap for i,cap in enumerate([5,8,9,12],1))
 M=max(M,sum(x*x for x in a))
assert M==36
c1,c2,c3,c4,d=map(F,['2.021','2.183','2.398','4','4.653'])
l2=1/c1-1/c2;l3=1/c1-1/c3;l4=1/c1-1/c4
beta=(l3-l2)/l2;gamma=(l4-l2)/l2
assert beta==F(434515,388476) and gamma==F(3672157,648000)
S=l2*(55-F('33.08'));C=55/c1-S;m=5*(121/C-d)/16
assert S==F(3551040,4411843) and C==F(116513960,4411843) and m==F(-103830661,4660558400)
g=lambda x:sum(c*comb(4,j)*x**(4-j)*(1-x)**j for j,c in enumerate([-d,c1,c2,c3,c4]))
for x,b in [(F('0.7476'),F('0.1358')),(F('0.74765'),F('0.1620')),(F('0.74767'),F('0.1725'))]:
 assert g(x)<0 and g(x)/m>b
 print('F',x,'necessary weight',g(x)/m,'>',b)
print(cnt,'maximum',best,'fractional witnesses',192,'cube supports',4368)
