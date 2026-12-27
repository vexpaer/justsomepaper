"""Independent exact quotient-graph contraction on rational-dot 17-point Bloch frames."""
from checkaff import *
from affine17 import A as AF
import numpy as np
from itertools import permutations
from math import lcm
from functools import lru_cache
def canon(g):
 return min(tuple(g[i][j]for i in p for j in p)for p in permutations(range(len(g))))
def calculator(b,n):
 D=lcm(*(x.denominator for row in b for x in row))
 A=np.array([[int(x*D)for x in row]for row in b],dtype=object)
 @lru_cache(None)
 def val(key):
  vtx=isqrt(len(key));g=[key[i*vtx:(i+1)*vtx]for i in range(vtx)]
  fs=[((i,j),A**g[i][j])for i,j in combinations(range(vtx),2)if g[i][j]]
  for _ in range(vtx):
   nodes=sorted({j for S,M in fs for j in S})
   if not nodes:break
   def cost(j):return len({k for S,M in fs if j in S for k in S})
   j=min(nodes,key=cost);group=[(S,M)for S,M in fs if j in S];fs=[(S,M)for S,M in fs if j not in S]
   union=sorted({k for S,M in group for k in S});prod0=1
   for S,M in group:prod0=prod0*M.reshape(tuple(n if k in S else 1 for k in union))
   result=prod0.sum(axis=union.index(j));fs.append((tuple(k for k in union if k!=j),result))
  num=prod(int(M)for S,M in fs);return F(num,n*D**7)
 def event(e):
  gen,g=eventgen(e);return val(canon(g))
 return event
def makeframe(a,b,c,mirrored):
 # Represent y as coefficient of sqrt(3); dot product has weight 3 there.
 g=[(F(1),F(0),F(0)),(F(-1,2),F(1,2),F(0)),(F(-1,2),F(-1,2),F(0))]
 for _ in range(a):g += [(F(1),F(0),F(0)),(F(-1),F(0),F(0))]
 for _ in range(b):g += [(F(0),F(0),F(1)),(F(0),F(0),F(-1))]
 for p,q in mirrored:
  g += [(p,F(0),q),(-p,F(0),-q),(p,F(0),-q),(-p,F(0),q)]
 assert len(g)==17
 W=[1,3,1];dot=lambda x,y:sum(w*s*t for w,s,t in zip(W,x,y))
 assert all(dot(x,x)==1 for x in g)and all(sum(x[j]for x in g)==0 for j in range(3))
 M=[[sum(x[i]*x[j]for x in g)for j in range(3)]for i in range(3)]
 assert all(M[i][j]==0 for i,j in combinations(range(3),2))
 ls=sorted([W[j]*M[j][j]for j in range(3)],reverse=True);x,y=[l/17 for l in ls[:2]]
 b=[[F(0)if i==j else (1+dot(g[i],g[j]))/15 for j in range(17)]for i in range(17)]
 return b,(x,x,y,y)
cases=[(a,7-a,0,[])for a in range(8)]+[(a,5-a,0,[(F(3,5),F(4,5))])for a in range(6)]
count=0
for ca in cases:
 b,box=makeframe(*ca);event=calculator(b,17);co,c,mu=af_coeff(17,box)
 q=[]
 for j,(a0,b0) in enumerate(events):q.append(event([j]))
 for i,j,*_ in options:q.append(-event([i,j]))
 for E in triples:q.append(event(E))
 for gen,sign,*_ in higher:q.append(sign*event(gen))
 assert len(q)==N
 for j,(p0,c0) in enumerate(zip(q,c)):
  cert=AF.cast(c0)+sum(co[k][j]*mu[k+2]for k in range(6))
  assert cert.lower<=p0,(ca,j,float(cert.lower-p0),float(p0),float(cert.lower))
  count+=1
 print('frame',ca[:2],len(q),'PASS',flush=True)
print('exact quotient checks',count,flush=True)
