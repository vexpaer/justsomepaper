"""Exact replay using independently recovered rank-one separators."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from random import Random
from cograph_stationary_cut import model,signature

def random_instance(n,p,rng):
    A=[[0]*n for _ in range(n)]
    def gen(nodes):
        if len(nodes)==1:
            return nodes[0],{nodes[0]:rng.randrange(1,p)}
        k=rng.randrange(1,len(nodes));Y,q=gen(nodes[:k]);Z,r=gen(nodes[k:])
        c=rng.randrange(1,p)
        for i,j in product(q,r):A[i][j]=A[j][i]=c*q[i]*r[j]%p
        w=rng.choice([(i,j) for i in range(p) for j in range(p) if i or j])
        return (Y,Z),{i:w[0]*v%p for i,v in q.items()}|{i:w[1]*v%p for i,v in r.items()}
    t,_=gen(list(range(n)))
    return A,t

def leafset(t):
    if type(t) is int:return [t]
    return sum((leafset(u) for u in t),[])

def recover(M,t,p):
    def inside(t):
        X=leafset(t)
        yy=[j for j in range(len(M)) if j not in X]
        v=next(([M[i][j] for i in X] for j in yy if any(M[i][j] for i in X)),None)
        assert v is not None
        k=next(i for i,z in enumerate(v) if z)
        u=pow(v[k],-1,p);v=[z*u%p for z in v]
        assert all(M[i][j]==v[h]*M[X[k]][j]%p for h,i in enumerate(X) for j in yy)
        return X,v
    def run(u,root=False):
        if type(u) is int:
            t,v=inside(u);return ('leaf',v[0]),t,v
        (D,X,q),(E,Y,r)=(run(i) for i in u)
        i=next(j for j,z in enumerate(q) if z);j=next(j for j,z in enumerate(r) if z)
        c=(M[X[i]][Y[j]] * pow(q[i]*r[j]%p,-1,p))%p
        assert all(M[x][y]==(c*q[a]*r[b])%p for a,x in enumerate(X) for b,y in enumerate(Y))
        if root:s,t=1,1
        else:
            V,v=inside(u);assert V==X+Y
            s=v[i]*pow(q[i],-1,p)%p
            t=v[len(X)+j]*pow(r[j],-1,p)%p
            assert v==[s*z%p for z in q]+[t*z%p for z in r]
            assert (s or t) and ((s and t) or c)
        return ('node',s,t,c,D,E),X+Y,[s*z%p for z in q]+[t*z%p for z in r]
    return run(t,True)[0]

@lru_cache(None)
def glue(a,b,c,s,t,p):
    k,M,u,v=model(s)
    l,N,x,y=model(t)
    W=[row+[c*u[i]*z%p for z in y] for i,row in enumerate(M)]
    W += [[c*x[i]*z%p for z in v]+row for i,row in enumerate(N)]
    U=[a*z%p for z in u]+[b*z%p for z in x]
    V=[a*z%p for z in v]+[b*z%p for z in y]
    r,s=signature(W,U,V,p)
    return s,Q(p)**(k+l-r)

def DP(lay,p):
    if lay[0]=='leaf':return {(True,False,True,False,0):-1,(False,True,False,True,0):1}
    _,a,b,c,L,R=lay
    P,Q0=DP(L,p),DP(R,p);out=defaultdict(Q)
    for (i,x),(j,y) in product(P.items(),Q0.items()):
        s,w=glue(a,b,c,i,j,p)
        out[s]+=x*y*w
    return {k:v for k,v in out.items() if v}

def oracle(A,p):
    from wh_multipartite_graph_cut import gauss
    n=len(A);val=Q(0)
    for m in range(1<<n):
        X=[i for i in range(n) if m>>i&1];Y=[i for i in range(n) if not (m>>i&1)]
        r=gauss([[A[i][j] for j in Y] for i in X],p)
        val+=Q((-1)**len(X),p**r)
    return val

def validate_field4():
    # GF(4), basis (1,u), relation u²=u+1. Trace z+z².
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x&4:x^=7
        return z
    def tr(x):return x^mul(x,x)
    for C in range(4):
        M=[[tr(mul(C,mul(1<<i,1<<j))) for j in range(2)] for i in range(2)]
        assert all(s in (0,1) for r in M for s in r)
        def g(x):return ((x&1)*M[0][0]+(x>>1)*M[1][1]+2*(x&1)*(x>>1)*M[0][1])%4
        for x,y in product(range(4),repeat=2):
            assert (g(x^y)-g(x)-g(y))%4==2*tr(mul(C,mul(x,y)))
    return 64

if __name__=='__main__':
    rng=Random(29122026)
    ks=0;big=0
    for p in (2,3,5,7,11):
        for n in range(2,11):
            for _ in range(15):
                A,t=random_instance(n,p,rng)
                layout=recover(A,t,p)
                val=sum(DP(layout,p).values())
                assert val==oracle(A,p)
                if n%2:assert val==0
                else:assert 0<=val<=(2-Q(2,p))**(n//2)
                ks+=1
        for n in (14,20,32,48,80):
            for _ in range(40):
                A,t=random_instance(n,p,rng)
                val=sum(DP(recover(A,t,p),p).values())
                assert 0<=val<=(2-Q(2,p))**(n//2)
                big+=1
        print(p,ks,big,flush=True)
    print('GF(4) quadratic phase identities:',validate_field4(),flush=True)
