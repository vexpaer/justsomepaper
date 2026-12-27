from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from math import factorial,prod
from reduce_full import key,rem
from reduce import parts
def calc(N):
 d=F(N,2)-1;q=F(N,6);beta=q-1;alpha=q-2
 @lru_cache(None)
 def reduce(k):
  if k is None:return {}
  n,E=k
  if n==0:return {k:F(1)}
  deg=Counter(i for a,b,t in E for i in (a,b));v=min(range(n),key=lambda i:deg[i])
  if deg[v]==0:return {i:N*w for i,w in reduce(rem(n,E,v)).items()}
  if deg[v]==1:
   e=next(e for e in E if v in e[:2])
   if e[2]>0:return {}
   return {i:d*w for i,w in reduce(rem(n,[x for x in E if v not in x[:2]],v)).items()}
  v=next((i for i in range(n)if deg[i]==2 and all(a!=b for a,b,t in E if i in (a,b))),None)
  if v is None:return {k:F(1)}
  nei=[(b if a==v else a,t)for a,b,t in E if v in (a,b)];rest=[e for e in E if v not in e[:2]]
  (a,p),(b,t)=nei;ans=Counter()
  def add(c,k):
   for i,w in reduce(k).items():ans[i]+=c*w
  if p==t==0:
   if a==b:add(q+beta,rem(n,rest,v))
   else:
    add(q,rem(n,rest,v));add(beta,rem(n,rest,v,(a,b)));add(alpha,rem(n,rest+[(a,b,0)],v))
   add(1,rem(n,rest+[(a,b,1)],v))
  elif p*t==0:
   p=max(p,t);add(beta,rem(n,rest+[(a,b,p)],v));add(F(1,2),rem(n,rest+[(a,b,p+1)],v))
  else:
   add(F(N,12),rem(n,rest+[(a,b,p+t)],v));add(F(1,4),rem(n,rest+[(a,b,p+t+1)],v))
  return dict(ans)
 ans=Counter()
 for p in parts(8):
  if any(a==b for a,b in zip(p,p[1:])):continue
  fact=1
  for cnt in Counter(p).values():fact*=(-1)**(cnt-1)*factorial(cnt-1)
  k=key(max(p)+1,[(a,b,0)for a,b in zip(p,p[1:])])
  for i,w in reduce(k).items():ans[i]+=fact*w
 return {k:w for k,w in ans.items() if w}

def forest_bound(N,k,r,d):
 n,E=k;C=Counter((min(i,j),max(i,j))for i,j,t in E if t==0);par=list(range(n))
 def find(i):
  while par[i]!=i:i=par[i]
  return i
 b=1
 for (i,j),m in sorted(C.items(),key=lambda x:-x[1]):
  i0,j0=find(i),find(j)
  if i0!=j0:par[i0]=j0;b*=d if m==1 else r
 return b*N**len({find(i)for i in range(n)})
def bound(N,delta,A):
 d=F(N,2)-1;q=F(N,6);beta=q-1;r0=F(N,3)-1;r=r0+delta/4;v=F(3,2)*delta**2
 T=d**3-(N-4)+3*beta**3+3*beta*v/4+delta*v/8
 # all uncolored cores grouped by shape
 u=Counter();err=F(0)
 for k,w in A.items():
  n,E=k;ps=[t for _,_,t in E if t]
  if ps:err+=abs(w)*forest_bound(N,k,r,d)*delta**sum(ps)/4**len(ps);continue
  u[n,tuple(sorted(Counter((a,b)for a,b,t in E).values()))]+=w
 c=u[2,(3,)]+sum(max(0,u[2,(t,)])for t in range(4,8));assert c<0
 o=u[0,()]+c*N*r0*r0/d
 g=u[3,(3,3)];b=-u[3,(3,4)];a=min(F(1),2*g/(3*b))
 o+=N*r*r*(g*a*a-b*a*a*a)
 # bound positive triangle terms by T, negative omitted
 o+=T*sum(max(0,w)for (n,shape),w in u.items()if n==3 and len(shape)==3)
 # four core terms same weighted trees
 o+=N*(15*r*r*d+5*r**3+11*r*d*d)
 return o,err,o+err
if __name__=='__main__':
 for N in range(13,17):
  A=calc(N);target=F(prod(range(N-7,N+1)),128)
  print('n',N,'terms',len(A),'target',target)
  for delta in map(F,[0,1,2,3,4,5,6]):
   if delta<=F(2*N,3):
    o,e,t=bound(N,delta,A);print(delta,round(float(o)),round(float(e)),round(float(t)),t<target)
