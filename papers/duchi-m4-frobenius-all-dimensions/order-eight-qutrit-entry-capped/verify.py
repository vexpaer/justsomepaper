from grouped import groups,graph_bound,bern_bound
from reducer import calc
from fractions import Fraction as F
from collections import Counter
from itertools import permutations
from math import prod,comb
from functools import lru_cache
@lru_cache(None)
def get(n,m):
 A=calc(n,m);G=groups(A)
 from reducer import key
 back=Counter()
 for (v,ep,supp),P in G.items():
  for ex,w in P.items():
   E=ep+tuple((a,b,0)for (a,b),j in zip(supp,ex)for _ in range(j))
   back[key(v,E)]+=w
 assert {k:w for k,w in back.items() if w}=={k:w for k,w in A.items() if any(t for _,_,t in k[1])}
 return A,G
def bound(N,delta,m=None,low=None,H=None):
 if m is None:m=F(N,12)
 d=F(N,3)-1;q=F(N,9)-m/3;beta=m-1
 hi=min(F(2*N,3),m+delta)
 if H is not None:hi=min(hi,H)
 lo=max(F(0),m-delta);p=min(F(1),hi*(1-F(2,N))-F(1,3))
 if p<=0:return None
 r=min(d*p,q+beta+F(2,3)*delta)
 A,G=get(N,m);u=Counter()
 Fmin=F(N*N,18) # trace S² min (2N/3)^2/8=N²/18
 Fmax=min(hi*F(2*N,3),8*m*m+2*m*(F(2*N,3)-8*m)+8*delta**2)
 H2=min(N*r,N*(q+beta)+Fmax-m*F(2*N,3))
 # general convex max for lambda_j inside [lo,hi], trace 2N/3
 lam=[];s=F(2*N,3)-8*lo
 if s<0 or s>8*(hi-lo):return None
 for j in range(8):a=min(hi-lo,s);lam.append(lo+a);s-=a
 Fmax=min(Fmax,sum(x*x for x in lam))
 Fmin=max(Fmin,lo*lo*8) 
 assert Fmin<=Fmax
 if low is not None:Fmin=max(Fmin,low**2+(F(2*N,3)-low)**2/7)
 H2=min(H2,N*(q+beta)+Fmax-m*F(2*N,3))
 # positive/negative cubic interval: tr lambda³ ≤ hi F or greedy lambda³
 T=d**3-(N-9)+2*N-8+min((hi-3)*(Fmax if hi>=3 else Fmin),sum(x**3 for x in lam)-3*Fmin)
 # previous centered variant may be much sharper
 if m==F(N,12):
  T=min(T,d**3-(N-9)+8*(m-1)**3+max(F(0),3*(m-1)+delta)*8*delta**2)
 T4=d**4+(N-9)+sum((x-1)**4 for x in lam)
 # For arbitrary hi<3, formula upper above valid. C³ nonnegative.
 assert T>=0 and H2>=0
 def graph(k):
  return graph_bound(N,k,r/p**2,d/p,T/p**3,T4/p**4,F(3,2)*hi)
 four=F(0)
 for k,w in A.items():
  n,E=k
  if not any(t for _,_,t in E):
   if n==4:
    assert w>=0
    four+=w*p**len(E)*graph(k)
   else:u[n,tuple(sorted(Counter((a,b)for a,b,t in E).values()))]+=w
 P={(i-2,):u[2,(i,)]*p**(i-2)for i in range(3,8)}
 a,_=bern_bound(P,(5,));assert a>=0
 o=u[0,()]+a*H2
 # for 3-vertex star with g A_i²−b A_i B_i, b>0 and bound B≥A²/r
 g=u[3,(3,3)];b=-u[3,(3,4)];assert b>0
 x=min(p,max(F(0),2*g/(3*b)))
 o+=N*r*r*(g*x*x-b*x*x*x)
 P=Counter()
 for (n,shape),w in u.items():
  if n!=3 or len(shape)!=3:continue
  for key in permutations(shape):P[tuple(i-1 for i in key)]+=w/6*p**(sum(key)-3)
 tr,_=bern_bound(P,(3,3,3));assert tr>=0
 o+=tr*T+four
 err=F(0)
 for (n,ep,supp),P in G.items():
  P={i:w for i,w in P.items()if w}
  if not P:continue
  mn=tuple(min(i[j]for i in P)for j in range(len(supp)))
  red={tuple(x-y for x,y in zip(i,mn)):w*p**(sum(i)-sum(mn))for i,w in P.items()}
  deg=tuple(max(i[j]for i in red)for j in range(len(supp)))
  up,dn=bern_bound(red,deg)
  co=max(up,-dn)
  ps=[t for a,b,t in ep]
  if all(a==b and t%2==0 for a,b,t in ep) or (len(ep)==2 and ep[0]==ep[1]):co=max(F(0),up)
  k=(n,tuple((a,b,0)for (a,b),z in zip(supp,mn)for _ in range(z))+ep)
  # graph_bound normalized colored row square = 3/2 hi
  base=co*p**sum(mn)*graph(k)*(F(2,3)**len(ep))*delta**sum(ps)
  def trace_interval(k):
   if k==1:return (Fmin-m*F(2*N,3),Fmax-m*F(2*N,3))
   if k%2==0:return F(0),F(2*N,3)*delta**k
   return -F(2*N,3)*delta**k,F(2*N,3)*delta**k
  def upper(w,R):return w*(R[1] if w>=0 else R[0])
  if n==1 and len(ep)==1:
   base=min(base,upper(P[()],trace_interval(ps[0])))
  if n==2 and not supp and len(ep)==2 and ep[0][0]==ep[0][1]==0 and ep[1][0]==ep[1][1]==1 and ps==[1,1]:
   w=P[()];LB,UB=trace_interval(1)
   base=min(base,w*(max(LB**2,UB**2) if w>=0 else (F(0)if LB<=0<=UB else min(LB**2,UB**2))))
  if n==2 and len(ep)==2 and all(a==0 and b==1 for a,b,t in ep):
   t,u=ps;co=max(up,-dn) if t!=u else max(0,up)
   base=min(base,co*p**sum(mn)*Fmax*delta**(t+u))
  if n==2 and len(ep)==1 and len(supp)==1:
   k=ps[0]
   if ep[0][0]==ep[0][1]:
    e=mn[0];rmin=max(F(0),q+beta-F(2,3)*delta)
    rlo=d if e==1 else rmin**(e-1)/d**(e-2)
    rhi=d if e==1 else r*p**(e-2)
    U=max(up*rhi,up*rlo);L=min(dn*rhi,dn*rlo)
    if k%2==0:v=upper(U,trace_interval(k))
    else:v=upper((U+L)/2,trace_interval(k))+(U-L)/2*F(2*N,3)*delta**k
    base=min(base,v)
   else:
    C=Counter()
    for (i,),w in P.items():
     for j in range(1,i+1):C[j]+=w*comb(i,j)*F(1,3)**(i-j)
    val=upper(-sum(P.values()),trace_interval(k))
    for j,w in C.items():
     if j==1 and k==1:
      minZ=Fmin*(Fmin/F(2*N,3)-m) if m<=F(2,1)*Fmin/F(2*N,3) else -delta*Fmax
      maxZ=(hi-m)*Fmax
      if m==F(N,12):
       f=Fmax-F(N*N,18);maxZ=min(maxZ,(2*m+delta)*f)
       minZ=max(minZ,(2*m-delta)*(Fmin-F(N*N,18)) if delta<=2*m else (2*m-delta)*f)
      Z=(minZ,maxZ)
     elif k%2==0:Z=(F(0),Fmax*delta**k*F(2,3)**(j-1))
     else:Z=(-Fmax*delta**k*F(2,3)**(j-1),Fmax*delta**k*F(2,3)**(j-1))
     val+=upper(w,Z)
    base=min(base,val)
  err+=base
 return o+err,o,err,p

if __name__=="__main__":
 from math import ceil
 for N,delta in [(10,F(1,4)),(11,F(37,100)),(12,F(51,100))]:
  target=F(prod(range(N-7,N+1)),3**7)
  b,o,e,p=bound(N,delta)
  assert b<target
  v=F(40,27)*delta**2
  print("COV",N,"delta",delta,"variance cap",v,"entry cap",p,"upper",b,"ceiling",ceil(b),"target",target)
 for N,H,m in [(10,F(23,25),F(43,75)),(11,F(53,50),F(53,100)),(12,F(131,100),F(131,200))]:
  lo=max(F(0),F(2*N,3)-7*H)
  delta=max(H-m,m-lo)
  assert m-delta<=lo and m+delta>=H
  b,o,e,p=bound(N,delta,m,H=H)
  target=F(prod(range(N-7,N+1)),3**7)
  assert b<target
  print("SPECTRAL",N,"H",H,"center",m,"delta",delta,"entry cap",p,"upper",b,"ceiling",ceil(b),"target",target)
