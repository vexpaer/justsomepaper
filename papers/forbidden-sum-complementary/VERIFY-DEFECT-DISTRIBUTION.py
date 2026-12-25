"""Exact prefix defect counts and limiting frequency endpoints.
No third-party dependencies. Main wave identity is taken from the cited paper.
"""
from fractions import Fraction as F
from bisect import bisect_right
from math import prod,log
import random

def weights(m,E):
    w=[0]*(m//2+1)
    for r in range(1,m+1):
        w[max(0,(E-r)//m+1)]+=1
    return tuple(w)

def phases(m,Q):
    M=(m+1)*(m-2)//2
    us=[1];ds=[1]
    while us[-1]<=Q:
        t=len(us)-1
        us.append(m*us[-1]+(M if t%2==0 else 1))
        ds.append(m*ds[-1]+(-1 if t%2==0 else 1))
    return us,ds

def wave(m,q,us,ds):
    assert q>=1
    t=bisect_right(us,q)-1
    M=(m+1)*(m-2)//2
    j=min(M,(q-us[t]+ds[t]-1)//ds[t])
    return M-j if t%2==0 else j

def exact_defect(m,q,r,us,ds):
    for d in range(min(q,m//2)+1):
        s=q-d
        if s==0 or m*s+wave(m,s,us,ds)<m*q+r:
            return d
    raise AssertionError(('envelope',m,q,r))

def prefix_counts(m,N):
    """Return exact counts d=0,...,floor(m/2) among n=1,...,N."""
    assert m>=3 and N>=0
    Q,R=divmod(N,m); D=m//2; M=(m+1)*(m-2)//2
    us,ds=phases(m,max(1,Q))
    v=[0]*(D+1);v[0]=min(m,N)
    def segment(a,b,E):
        b=min(Q-1,b)
        if a>b:return
        w=weights(m,E)
        for d in range(D+1):v[d]+=(b-a+1)*w[d]
        for q in range(a,min(b,a+D-1)+1):
            for d in range(D+1):v[d]-=w[d]
            for r in range(1,m+1):v[exact_defect(m,q,r,us,ds)]+=1
    for t in range(len(us)-1):
        u,delta=us[t],ds[t]
        start=M if t%2==0 else 0
        segment(u,u,start)
        for j in range(1,M):
            segment(u+(j-1)*delta+1,u+j*delta,start-j if t%2==0 else j)
        segment(u+(M-1)*delta+1,us[t+1]-1,0 if t%2==0 else M)
    if Q>=1:
        for r in range(1,R+1):v[exact_defect(m,Q,r,us,ds)]+=1
    assert sum(v)==N and min(v)>=0
    return tuple(v)

def phase(m,par):
    M=(m+1)*(m-2)//2
    return [(e,F(1,m+1)) for e in (range(M-1,0,-1) if par==0 else range(1,M))]+[(0 if par==0 else M,F(1))]

def limit_vectors(m):
    c=F(m+2,2*(m+1)); D=m//2
    total=[[sum(l*weights(m,e)[d] for e,l in phase(m,p)) for d in range(D+1)] for p in (0,1)]
    vals=[]; products=[F(1)]*(D+1)
    for p in (0,1):
        h=[(total[1-p][d]/m+total[p][d]/m**2)/(1-F(1,m**2)) for d in range(D+1)]
        x=c
        vals.append(tuple(t/(m*x) for t in h))
        for e,l in phase(m,p):
            for d,w in enumerate(weights(m,e)):
                h[d]+=l*w
                products[d]*=((x+l)/x)**w
            x+=l
            vals.append(tuple(t/(m*x) for t in h))
        assert x==m*c
    assert prod(products)==m**(2*m)
    assert all(sum(v)==1 for v in vals)
    return vals,products

def greedy_a(m,N):
    # Independent greedy forbidden set; no wave, rank-select, or phase formulas.
    a=[]; banned=set(); k=1; rolling=0
    while len(a)<N:
        while k in banned:k+=1
        a.append(k);rolling+=k
        if len(a)>m:rolling-=a[-m-1]
        if len(a)>=m:banned.add(rolling)
        k+=1
    return a

if __name__=='__main__':
    rng=random.Random(20261225); terms=0; counts=0; endpoints=0
    for m in range(3,13):
        N=200_000
        A=greedy_a(m,N);terms+=N
        # Independent sampled prefix histogram including small n, aligned
        # boundaries, random truncation and the full prefix.
        targets=set(range(0,2*m+1))|{N}|{rng.randrange(N+1) for _ in range(150)}
        us,ds=phases(m,N//m+1);M=(m+1)*(m-2)//2
        for t,u in enumerate(us[:-1]):
            for j in range(M):
                for q in (u+j*ds[t],u+j*ds[t]+1):
                    for shift in [-1,0,1]:
                        z=m*q+shift
                        if 0<=z<=N:targets.add(z)
        v=[0]*(m//2+1)
        for i,a in enumerate(A,1):
            d=(i-1)//m+i-a
            assert d==exact_defect(m,(i-1)//m,(i-1)%m+1,us,ds)
            v[d]+=1
            if i in targets:
                assert tuple(v)==prefix_counts(m,i),(m,i,v,prefix_counts(m,i));counts+=1
        assert prefix_counts(m,0)==(0,)*(m//2+1)
        vals,P=limit_vectors(m)
        # Sharp general equality liminf for m>=4; upper finite formula.
        if m>=4:
            assert min(v[0] for v in vals)==F(m+1,m*(m-1)*(m-2))
            c=F(m+2,2*(m+1));H=m*(m-1)//2;h=F(m*m+H,m*m-1)
            assert max(v[0] for v in vals)==max((h+F(k*m-k*(k+1)//2,m+1))/(m*(c+F(k,m+1))) for k in range(m))
        # Check the exact phase-endpoint count against the limiting endpoint
        # vectors at dramatically large phases. Discrepancies are O(log N).
        c=F(m+2,2*(m+1))
        for p in (0,1):
            t=24+p
            u,d=phases(m,m**(t+3));scale=m**(t+1);x=c
            actual_u=u[t]
            vi=p*M
            points=[actual_u]+[actual_u+j*d[t] for j in range(1,M)]+[u[t+1]]
            # Original start points differ from limiting normalized endpoints
            # by O_m(1) and cumulative histogram by O_m(t).
            ref=vals[p*(M+1):p*(M+1)+M+1]
            for q,w in zip(points,ref):
                z=prefix_counts(m,m*q)
                assert all(abs(F(a,m*q)-b)<F(100*m*M*(t+1),m*q) for a,b in zip(z,w)),(m,p,q,w,z)
                endpoints+=1
        print(m,'prefix and phase controls pass; equality limits',min(v[0] for v in vals),max(v[0] for v in vals),'log products',P)
    for m in (3,4):
        vals,P=limit_vectors(m)
        print('m=',m,'all defect lower/upper and log products',[(str(min(v[j] for v in vals)),str(max(v[j] for v in vals)),str(P[j])) for j in range(m//2+1)])
    print('PASS:',terms,'independent greedy terms;',counts,'exact prefix histograms;',endpoints,'huge phase-endpoint controls')
