"""Exact fixed-state signed cut-rank contraction on a cotree over F_p."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

def solve(M,b,p):
    """Full rank and arbitrary particular solution if consistent."""
    R=len(M);C=len(M[0]) if R else 0
    B=[[x%p for x in row]+[z%p] for row,z in zip(M,b,strict=True)]
    rank=0; pivots=[]
    for j in range(C):
        t=next((i for i in range(rank,R) if B[i][j]),None)
        if t is None:continue
        B[rank],B[t]=B[t],B[rank]
        inv=pow(B[rank][j],-1,p)
        B[rank]=[(z*inv)%p for z in B[rank]]
        for i in range(R):
            if i==rank:continue
            a=B[i][j]
            B[i]=[(x-a*y)%p for x,y in zip(B[i],B[rank])]
        pivots.append(j);rank+=1
    if any(B[i][-1] for i in range(rank,R)):return rank,None
    z=[0]*C
    for i,j in enumerate(pivots):z[j]=B[i][-1]
    return rank,z

def signature(M,u,v,p):
    assert len(M)==len(u) and all(len(row)==len(v) for row in M)
    TM=[[M[i][j] for i in range(len(M))] for j in range(len(v))]
    rk,x=solve(M,u,p); rk2,y=solve(TM,v,p);assert rk==rk2
    noncol=x is None;nonrow=y is None
    alpha=sum(a*b for a,b in zip(x,v))%p if not noncol and not nonrow else 0
    return rk,(any(u),any(v),noncol,nonrow,alpha)

def model(s):
    hu,hv,nu,nv,a=s
    ku=hu and not nu;kv=hv and not nv
    k=2 if ku and kv and not a else int(ku or kv)
    r=k+int(nu);c=k+int(nv)
    M=[[int(i==j and i<k) for j in range(c)] for i in range(r)]
    u=[0]*r;v=[0]*c
    if nu:u[-1]=1
    elif ku:u[0]=1
    if nv:v[-1]=1
    elif kv:
        j=int(ku and not a)
        v[j]=a if ku and a else 1
    return k,M,u,v

@lru_cache(None)
def glue(kind,x,y,p):
    k,M,u,v=model(x)
    l,N,a,b=model(y)
    c=int(kind)
    W=[row+[c*u[i]*z for z in b] for i,row in enumerate(M)]
    W += [[c*a[i]*z for z in v]+row for i,row in enumerate(N)]
    r,s=signature(W,u+a,v+b,p)
    return s,Q(p)**(k+l-r)

def contract(t,p):
    if t==0:return {(True,False,True,False,0):-1,(False,True,False,True,0):1}
    kind,*children=t
    L=contract(children[0],p)
    for u in children[1:]:
        M=contract(u,p);D=defaultdict(Q)
        for (i,x),(j,y) in product(L.items(),M.items()):
            s,c=glue(kind,i,j,p)
            D[s]+=x*y*c
        L={k:v for k,v in D.items() if v}
    return L

def graph(t):
    if t==0:return [[0]]
    k,*ch=t
    M=graph(ch[0])
    for x in ch[1:]:
        N=graph(x);n=len(M);m=len(N)
        M=[p+[k]*m for p in M]+[[k]*n+p for p in N]
    return M

def oracle(t,p):
    from wh_multipartite_graph_cut import gauss
    G=graph(t); n=len(G)
    ans=defaultdict(Q)
    for s in range(1<<n):
        a=[i for i in range(n) if s>>i&1];b=[i for i in range(n) if not (s>>i&1)]
        M=[[G[i][j] for j in b] for i in a]
        r,q=signature(M,[1]*len(a),[1]*len(b),p)
        assert r==gauss([row[:] for row in M],p)
        ans[q]+=Q((-1)**len(a),p**r)
    return {k:v for k,v in ans.items() if v}

def random_tree(n,R):
    if n==1:return 0
    i=R.randrange(1,n)
    return R.randrange(2), random_tree(i,R),random_tree(n-i,R)

if __name__=='__main__':
    from random import Random
    r=Random(20261209)
    count=0
    for p in [2,3,5,7]:
        for n in range(1,12):
            for j in range(14):
                t=random_tree(n,r)
                L=contract(t,p)
                assert L==oracle(t,p),(p,n,t,L,oracle(t,p))
                C=sum(L.values())
                if n%2:assert C==0
                else:assert 0<=C<=(2-Q(2,p))**(n//2),(p,n,t,C)
                count+=1
        print(p,count,'oracle dictionaries matched',flush=True)
    for p in [3,5,7,11]:
        for n in (12,14,20,40,80,160):
            for j in range(50):
                t=random_tree(n,r);C=sum(contract(t,p).values())
                assert 0<=C<=(2-Q(2,p))**(n//2),(p,n,t,C)
    print('1200 larger exact tests; no violation',flush=True)
