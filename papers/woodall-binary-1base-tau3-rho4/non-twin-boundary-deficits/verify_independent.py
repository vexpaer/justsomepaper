from random import Random
from itertools import combinations
rng=Random(20261224)
def profile(arcs,k,n):
    F=(1<<k)-1; f=[None]*(F+1); tau=None
    for U in range(1<<n):
        if any((U>>v&1) and not(U>>u&1) for u,v,w in arcs):continue
        cut=[w for u,v,w in arcs if (U>>u&1) and not(U>>v&1)]
        a=sum(cut); S=U&F
        if f[S] is None or a<f[S]:f[S]=a
        if cut and (tau is None or a<tau):tau=a
    return f,tau
def env(f,t,F,rev=False):
    h=[0 if i in (0,F) or f[F^i if rev else i] is None else max(0,t-f[F^i if rev else i]) for i in range(F+1)]
    p=h[:]
    for S in range(1,F+1):
        T=S
        while T:
            h[S]=max(h[S],p[T]+h[S^T]);T=(T-1)&S
    return h
def comps(k,t):
    if k==1:yield(t,);return
    for x in range(t+1):
        for tail in comps(k-1,t-x):yield(x,)+tail
def chk(a,b,k,n):
    F=(1<<k)-1
    _,t=profile(a+b,k,n)
    if not t:return None
    f,_=profile(a,k,n);g,_=profile(b,k,n)
    h=env(f,t,F);j=env(g,t,F,True)
    cond=all(h[S]+j[F^S]<=t for S in range(F+1))
    feasible=False
    for c in comps(k,t):
        if all((f[S] is None or sum(c[i] for i in range(k) if S>>i&1)>=t-f[S]) and (g[S] is None or sum(c[i] for i in range(k) if S>>i&1)<=g[S]) for S in range(1,F)):
            feasible=True;break
    assert feasible==cond
    checks=1
    for H in [h,j]:
        if H[F]>t:continue
        H[F]=t
        for S in range(F+1):
            for T in range(F+1):
                assert H[S]+H[T]<=H[S|T]+H[S&T]
                checks+=1
    return checks,cond
a=[(4,0,5),(4,2,0),(4,3,0),(5,0,2),(5,1,1),(5,2,8)]
b=[(0,6,2),(1,6,4),(1,7,7),(2,6,3),(2,7,2),(3,6,1)]
_,t=profile(a+b,4,8); ff,_=profile(b,4,8);h=env(ff,t,15,True)
assert t==5 and [h[i] for i in (14,7,6,15)]==[3,4,2,4]
assert h[14]+h[7]>h[6]+h[15]
tests=checks=accepted=internal=0
for z in range(3000):
    k=rng.randrange(2,6);n=k+4
    a=[(u,v,rng.randrange(7)) for u in (k,k+1) for v in range(k) if rng.random()<.7]
    b=[(u,v,rng.randrange(7)) for u in range(k) for v in (k+2,k+3) if rng.random()<.7]
    # include arcs internal to boundary, on at most one side
    for u,v in combinations(range(k),2):
        if rng.random()<.17:
            arc=(u,v,rng.randrange(7))
            (a if rng.random()<.5 else b).append(arc)
    r=chk(a,b,k,n)
    if r:tests+=1;checks+=r[0];accepted+=r[1];internal+=any(u<k and v<k for u,v,w in a+b)
print("PASS",tests,"direct exhaustive capacity comparisons;",accepted,"feasible;",internal,"with internal boundary arcs;",checks,"exact envelope inequalities; unnormalized counterexample verified")
