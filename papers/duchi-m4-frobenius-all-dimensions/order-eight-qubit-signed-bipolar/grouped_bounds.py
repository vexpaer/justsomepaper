from spectral_bounds import *
def groups(A):
 out={}
 for (n,edges),w in A.items():
  ep=tuple((a,b,t)for a,b,t in edges if t)
  if not ep:continue
  c=Counter((a,b)for a,b,t in edges if t==0)
  # canonize colored+unweighted ordinary support, then average all automorphisms
  keys=[]
  for p in permutations(range(n)):
   pe=tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),t)for a,b,t in ep))
   C={(min(p[a],p[b]),max(p[a],p[b])):h for (a,b),h in c.items()}
   key=(n,pe,tuple(sorted(C)))
   keys.append((key,tuple(C[i]for i in key[2])))
  k=min(key for key,_ in keys)
  I=[v for key,v in keys if key==k]
  P=out.setdefault(k,Counter())
  for v in I:P[v]+=w/len(I)
 return out
def graph_bound(N,k,r,d,T,T4,hi):
 n,E=k;C=Counter((a,b)for a,b,t in E if t==0);Z=Counter((a,b)for a,b,t in E if t>0)
 costs={}
 for (a,b)in set(C)|set(Z):
  m=C[a,b];z=Z[a,b]
  if a==b:continue
  costs[a,b]=min(d if m==1 else r if m>=2 else N,(N+hi)/2 if z==1 else hi if z>=2 else N)
 def forest(cycle=()):
  parent=list(range(n));ans=F(1)
  if cycle:
   for i in cycle:parent[i]=cycle[0]
   ans=T if len(cycle)==3 else T4
  def find(i):
   while parent[i]!=i:i=parent[i]
   return i
  for (a,b),v in sorted(costs.items(),key=lambda x:x[1]):
   i,j=find(a),find(b)
   if i!=j:parent[i]=j;ans*=v
  return ans*N**(len({find(i)for i in range(n)})-bool(cycle))
 best=forest()
 for sz in [3,4]:
  for cycle in permutations(range(n),sz):
   es=[tuple(sorted((cycle[j],cycle[(j+1)%sz])))for j in range(sz)]
   if all(e in C for e in es):best=min(best,forest(cycle))
 return best
def grouped_bound(N,m,delta,A,G=None,L=None,covcap=False):
 d=F(N,2)-1;q=(N-m)/4;beta=m/2-1;r=q+beta+delta/4
 o,c,tr=uncolored(N,m,delta,A,L,covcap)
 lo,hi,Fmin,Fmax,lam=spectral(N,m,delta,L,covcap)
 T=d**3-(N-4)+F(3*N,2)-3+min(max((hi/8-F(3,4))*Fmax,(hi/8-F(3,4))*Fmin),sum(t**3 for t in lam)/8-3*Fmin/4)
 T4=d**4+(N-4)+sum((t/2-1)**4 for t in lam)
 def forest_bound(N,k,r,d):return graph_bound(N,k,r,d,T,T4,hi)
 err=F(0)
 if G is None:G=groups(A)
 for (n,ep,supp),P in G.items():
  P={i:w for i,w in P.items()if w}
  if not P:continue
  mn=tuple(min(i[j]for i in P)for j in range(len(supp)))
  red={tuple(x-y for x,y in zip(i,mn)):w for i,w in P.items()}
  deg=tuple(max(i[j]for i in red)for j in range(len(supp)))
  up,dn=bern_bound(red,deg)
  # absolute product bound; if all colored edges are positive-even loops product nonnegative
  ps=[t for a,b,t in ep]
  # Signed trace bounds from eigenvalues of M. For n=1 and one colored loop.
  lo,hi,Fmin,Fmax,lam=spectral(N,m,delta,L,covcap)
  def trace_interval(p):
   if p==1:return (Fmin-m*N)/4,(Fmax-m*N)/4
   if p%2==0:return F(0),N*delta**p/4
   LB=-min(N*delta**p,(2 if m<=F(N,3) else 3)*m**(p+1)*F(p**p,(p+1)**(p+1)))/4
   return LB,N*delta**p/4
  def upper(w,interval):return w*(interval[1] if w>=0 else interval[0])
  # Polynomial times a single loop or off-diagonal colored kernel.
  if n==2 and len(ep)==1 and len(supp)==1:
   p=ps[0];co=max(up,-dn);base=co*forest_bound(N,(n,tuple((a,b,0)for (a,b),z in zip(supp,mn)for _ in range(z))+ep),r,d)*delta**p/4
   if ep[0][0]==ep[0][1]:
    deg0=mn[0]
    rmin=q+beta+(lo-m)/4
    rlo=d if deg0==1 else max(0,rmin)**(deg0-1)/d**(deg0-2)
    rhi=d if deg0==1 else r
    u=max(up*rhi,up*rlo);l=min(dn*rhi,dn*rlo)
    TL,TU=trace_interval(p)
    if p%2==0:
     v=upper(u,(TL,TU))
    else:
     mid=(u+l)/2;rad=(u-l)/2
     v=upper(mid,(TL,TU))+rad*N*delta**p/4
    err+=min(base,v);continue
   else:
    C=Counter()
    for (i,),w in P.items():
     for j in range(1,i+1):C[j]+=w*F(comb(i,j),2**i)
    val=upper(-sum(P.values()),trace_interval(p))
    for j,w in C.items():
     if j==1 and p==1:
      minZ=max(-delta*Fmax,Fmin*(Fmin/N-m)) if m<=F(2*N,3) else -delta*Fmax
      maxZ=(hi-m)*Fmax
      if m==F(N,3):
       v=Fmax-F(N*N,3);maxZ=min(maxZ,(2*m+delta)*v)
      Z=(minZ/4,maxZ/4)
     elif p%2==0:Z=(F(0),Fmax*delta**p/4)
     else:Z=(-Fmax*delta**p/4,Fmax*delta**p/4)
     val+=upper(w,Z)
    err+=min(base,val);continue
  if n==1 and len(ep)==1:
   p=ps[0];w=P[()]
   if p==1:LB=(Fmin-m*N)/4;UB=(Fmax-m*N)/4
   elif p%2==0:LB=F(0);UB=N*delta**p/4
   else:
    LB=-min(N*delta**p,(2 if m<=F(N,3) else 3)*m**(p+1)*F(p**p,(p+1)**(p+1)))/4
    UB=N*delta**p/4
   err+=w*(UB if w>=0 else LB)
   continue
  # Two independent identical trace loops, no ordinary edges.
  if n==2 and not supp and len(ep)==2 and ep[0][0]==ep[0][1]==0 and ep[1][0]==ep[1][1]==1 and ps==[1,1]:
   w=P[()];LB=(Fmin-m*N)/4;UB=(Fmax-m*N)/4
   err+=w*(max(LB**2,UB**2) if w>=0 else (F(0)if LB<=0<=UB else min(LB**2,UB**2)))
   continue
  # Parallel colored edges: absolute sum via spectral Frobenius; extra C weights <=1.
  if n==2 and len(ep)==2 and all(a==0 and b==1 for a,b,t in ep):
   p,t=ps
   bound_pair=Fmax*delta**(p+t)/16
   absco=max(up,-dn)
   if p==t:absco=max(0,up)
   err+=min(absco*bound_pair,absco*forest_bound(N,(n,tuple((a,b,0)for (a,b),z in zip(supp,mn)for _ in range(z))+ep),r,d)*delta**sum(ps)/4**len(ps))
   continue
  if all(a==b and t%2==0 for a,b,t in ep):co=max(0,up)
  elif len(ep)==2 and ep[0]==ep[1]:co=max(0,up)
  else:co=max(up,-dn)
  k=(n,tuple((a,b,0)for (a,b),z in zip(supp,mn)for _ in range(z))+ep)
  err+=co*forest_bound(N,k,r,d)*delta**sum(ps)/4**len(ps)
 return o+err,o,err,c,tr
