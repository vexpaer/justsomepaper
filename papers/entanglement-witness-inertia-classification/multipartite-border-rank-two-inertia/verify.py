"""Exact CP-rank-two Jacobians and independent three-budget comparison."""
from itertools import product
from math import prod
import numpy as np
from tucker_audit_reference import ideals,grid,rank,P
rng=np.random.default_rng(101)
def graphrank(I,d):
    if not I:return 0,0,0,0
    V=[(i,a) for i,n in enumerate(d) for a in range(1,n)
       if tuple(a if j==i else 0 for j in range(len(d))) in I]
    adj={v:set() for v in V};tau=0
    for x in I:
        supp=[(i,a) for i,a in enumerate(x) if a]
        if len(supp)==2: a,b=supp;adj[a].add(b);adj[b].add(a)
        if len(supp)>=3: tau=1
    colors={};bip=0
    for v in V:
        if v in colors:continue
        colors[v]=0;Q=[v];ok=True
        for w in Q:
            for u in adj[w]:
                if u in colors:
                    if colors[u]==colors[w]:ok=False
                else:colors[u]=1-colors[w];Q.append(u)
        bip+=ok
    return 1+2*len(V)-bip+tau,len(V),bip,tau
def jac(d):
    D=grid(d);T=len(d);V=[(i,a) for i,n in enumerate(d) for a in range(1,n)]
    la=int(rng.integers(1,P-1));u=[np.r_[1,rng.integers(1,P,size=n-1)] for n in d];v=[np.r_[1,rng.integers(1,P,size=n-1)] for n in d]
    J=np.zeros((len(D),2+2*len(V)),dtype=np.int64)
    for row,x in enumerate(D):
        U=prod(int(u[i][a]) for i,a in enumerate(x))%P
        W=prod(int(v[i][a]) for i,a in enumerate(x))%P
        J[row,0]=(la*U+(1-la)*W)%P;J[row,1]=(U-W)%P
        for z,(i,a) in enumerate(V):
            if x[i]==a:
                J[row,2+z]=la*prod(int(u[j][x[j]]) for j in range(T) if j!=i)%P
                J[row,2+len(V)+z]=(1-la)*prod(int(v[j][x[j]]) for j in range(T) if j!=i)%P
    return D,J
def budgets(d):
    N=prod(d);f=[0]*(N+1);T=len(d)
    for n in product(*(range(v) for v in d)):
        s=sum(n)
        for mask in range(1,(1<<T)-1):
            a=sum(n[i] for i in range(T) if mask>>i&1);b=s-a
            if min(a,b)>0 and 2*s<=N:f[2*s]=max(f[2*s],(a-1)*(b-1))
        if sum(v>0 for v in n)>=3:
            E=sum(n[i]*n[j] for i in range(T) for j in range(i+1,T))
            if 1+2*s<=N:f[1+2*s]=max(f[1+2*s],E-s)
            if 2+2*s<=N:f[2+2*s]=max(f[2+2*s],prod(1+v for v in n)-2*s-2)
    for r in range(1,N+1):f[r]=max(f[r],f[r-1])
    return [min(q,N-r) for r,q in enumerate(f)]
def audit(d):
    full=ideals(d);N=prod(d);D,J=jac(d);loc={x:i for i,x in enumerate(D)}
    f=[0]*(N+1);nr=0;counts=0
    for I in full:
        r,v,b,t=graphrank(I,d);q=len(I)-r;assert q>=0
        f[r]=max(f[r],q);counts+=1
        if len(full)<3000 or rng.integers(5)==0:
            rows=[loc[x] for x in I];rj=rank(J[rows,:])
            for retry in range(4):
                if rj==r: break
                _,J2=jac(d);rj=max(rj,rank(J2[rows,:]))
            assert rj==r,(d,I,rj,r)
            nr+=1
    for r in range(1,N+1):f[r]=max(f[r],f[r-1])
    f=[min(q,N-r) for r,q in enumerate(f)]
    g=budgets(d);assert g==f,(d,g,f)
    counts+=N+1
    print(d,len(full),"exact Jacobians",nr,"budget checks",counts,"max",max(f),flush=True)
    return nr,counts
if __name__=="__main__":
    dims=[(2,2),(3,4),(2,2,2),(2,3,4),(3,3,3),(3,4,4),(2,2,2,2),(2,2,3,3),(2,2,2,2,2)]
    rs=[audit(d) for d in dims]
    print("PASS",sum(a for a,b in rs),"modular Jacobian ranks;",sum(b for a,b in rs),"combinatorial equalities")
