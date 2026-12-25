#!/usr/bin/env python3
"""Independent integer-flow replay of the linear dense-deletion theorem."""
from collections import deque, Counter
from fractions import Fraction
from itertools import combinations
from random import Random
from math import ceil, isqrt

rng=Random(20261225)
counts=Counter()

class Dinic:
    def __init__(self,n):
        self.g=[[] for _ in range(n)]
    def add(self,u,v,c):
        assert c>=0
        a=[v,c,len(self.g[v]),c]
        b=[u,0,len(self.g[u]),0]
        self.g[u].append(a); self.g[v].append(b)
        return a
    def flow(self,s,t):
        g=self.g; n=len(g); out=0
        while True:
            level=[-1]*n; level[s]=0; Q=deque([s])
            while Q:
                u=Q.popleft()
                for v,c,rev,orig in g[u]:
                    if c and level[v]<0:
                        level[v]=level[u]+1;Q.append(v)
            if level[t]<0:return out
            cur=[0]*n
            def dfs(u,a):
                if u==t:return a
                while cur[u]<len(g[u]):
                    e=g[u][cur[u]];v,c,rev,_=e
                    if c and level[v]==level[u]+1:
                        z=dfs(v,min(a,c))
                        if z:
                            e[1]-=z;g[v][rev][1]+=z;return z
                    cur[u]+=1
                return 0
            while True:
                z=dfs(s,10**100)
                if not z:break
                out+=z

def amount(a): return a[3]-a[1]
def bounded_flow(n, arcs, supplies=None):
    # arcs=(u,v,l,h), supplies=out-in; lex order preserved.
    if supplies is None: supplies=[0]*n
    b=list(supplies); ss=n; tt=n+1
    D=Dinic(n+2); refs=[]
    for u,v,l,h in arcs:
        b[u]-=l;b[v]+=l
        refs.append(D.add(u,v,h-l))
    target=0
    for i,x in enumerate(b):
        if x>0: D.add(ss,i,x);target+=x
        elif x<0: D.add(i,tt,-x)
    assert sum(b)==0
    assert D.flow(ss,tt)==target
    z=[l+amount(a) for (_,_,l,h),a in zip(arcs,refs)]
    b=[0]*n
    for (u,v,l,h),x in zip(arcs,z):
        assert l<=x<=h
        b[u]+=x;b[v]-=x
    assert b==supplies
    return z

def maximal_bicliques(p,q,H):
    nr=[set() for i in range(p)]; nc=[set() for j in range(q)]
    for i,j in H: nr[i].add(j);nc[j].add(i)
    ans=set()
    for j in range(q):
        row=sorted(nc[j])
        for t in range(1,len(row)+1):
            for I in combinations(row,t):
                J=set.intersection(*(nr[i] for i in I))
                X=set.intersection(*(nc[jj] for jj in J))
                ans.add((tuple(sorted(X)),tuple(sorted(J))))
    return sorted(ans)

def forced_value(p,q,H,O,N,i,j):
    # maximum-weight independent set in the allowed bipartite graph,
    # forced to contain source i and sink j. Return W - optimum.
    W=sum(O); inf=2*W+1; ss=p+q;tt=ss+1
    F=Dinic(p+q+2)
    for k,x in enumerate(O): F.add(ss,k,inf if k==i else x)
    for l,x in enumerate(N): F.add(p+l,tt,inf if l==j else x)
    for k in range(p):
        for l in range(q):
            if (k,l) not in H:F.add(k,p+l,inf)
    z=F.flow(ss,tt)
    assert z<inf
    return z-W

def data(p,q,src,snk,arcs,w):
    ns=len(src); nt=len(snk)
    assert ns and nt
    C=[[0]*q for i in range(p)]
    a=[0]*ns;b=[0]*nt
    for (u,v),z in zip(arcs,w):
        a[u]+=z;b[v]+=z;C[src[u]][snk[v]]+=z
    O=[sum(row) for row in C]
    N=[sum(C[i][j] for i in range(p)) for j in range(q)]
    return C,a,b,O,N,sum(O)

def values(bs,O,N,W):
    return [W-sum(O[i] for i in I)-sum(N[j] for j in J) for I,J in bs]

def get_ranges(w,t):
    return w//t,(w+t-1)//t

def one_peel(p,q,d,E,H,src,snk,arcs,w,bs,do_oracle=True):
    ns=len(src); nt=len(snk)
    C,a,b,O,N,W=data(p,q,src,snk,arcs,w)
    Cvals=values(bs,O,N,W)
    tau=min(a+b+Cvals)
    if tau<=1:
        return tau,[int(x>0) for x in w]
    low=[(I,J) for (I,J),v in zip(bs,Cvals) if v<E*tau]
    Ih=sorted({i for I,J in low for i in I})
    Jh=sorted({j for I,J in low for j in J})
    if do_oracle:
        uv=[]
        for i,j in sorted(H):
            oracle=forced_value(p,q,H,O,N,i,j)
            brute=min(x for (I,J),x in zip(bs,Cvals) if i in I and j in J)
            assert oracle==brute
            counts['forced_oracles']+=1
            if oracle<E*tau:uv.append((i,j))
        assert Ih==sorted({i for i,j in uv}) and Jh==sorted({j for i,j in uv})

    # Independent fractional row truncations. Normalize each original
    # source cluster to tau, and separately each sink cluster to tau.
    Nj=[sum(Fraction(C[i][j]*tau,O[i]) for i in range(p)) for j in range(q)]
    Oi=[sum(Fraction(C[i][j]*tau,N[j]) for j in range(q)) for i in range(p)]
    assert sum(Nj)==p*tau and sum(Oi)==q*tau
    for I,J in low:
        sC=p*tau-len(I)*tau-sum(Nj[j] for j in J)
        tC=q*tau-len(J)*tau-sum(Oi[i] for i in I)
        real=W-sum(O[i] for i in I)-sum(N[j] for j in J)
        assert 0<=sC<=real<E*tau and 0<=tC<=real<E*tau
        counts['fraction_cut_checks']+=2
    ssum=Fraction(0)
    for i in Ih:
        z=sum(Nj[j] for j in range(q) if (i,j) in H)
        assert z>(p-d-E)*tau
        ssum+=z
    tsum=Fraction(0)
    for j in Jh:
        z=sum(Oi[i] for i in range(p) if (i,j) in H)
        assert z>(q-d-E)*tau
        tsum+=z
    assert ssum<=d*p*tau and tsum<=d*q*tau
    assert len(Ih)<p and len(Jh)<q
    # One-sided degree budget; choose the shore with enough clusters.
    left = p >= d+E+(d*(d+E+1)+(E-2*d)-1)//(E-2*d)
    sp, support, norm = (p,Ih,Nj) if left else (q,Jh,Oi)
    assert sp*(E-2*d) >= (d+E)*(E-2*d)+d*(d+E+1)
    t=sp-d-E
    witness={}
    for I,J in low:
        for h in (I if left else J):
            witness.setdefault(h, J if left else I)
    if low:
        st=sum(sum(norm[j] for j in row) for row in witness.values())
        assert st > len(support)*t*tau
        for (I,J),cv in zip(bs,Cvals):
            i,j,aa=(len(I),len(J),len(set(I)&set(Ih))) if left else (len(J),len(I),len(set(J)&set(Jh)))
            Q=J if left else I
            n=sum(norm[jj] for jj in Q)
            assert st <= d*sp*tau-(i-aa)*n
            counts['degree_budget_audits']+=1
            if cv >= E*tau:
                k=1+len(support)+i+j-2*aa
                assert cv>=k*tau
                if k>E:
                    counts['high_k_gt_E']+=1
    counts['max_low_sources']=max(counts['max_low_sources'],len(Ih))
    counts['max_low_sinks']=max(counts['max_low_sinks'],len(Jh))
    counts['max_low_bicliques']=max(counts['max_low_bicliques'],len(low))

    # Network labels are arbitrary hashable tuples, mapped to integers.
    nodes={}
    def idx(x):
        if x not in nodes:nodes[x]=len(nodes)
        return nodes[x]
    A=[]
    def add(u,v,w0):
        l,h=get_ranges(w0,tau)
        A.append((idx(u),idx(v),l,h))
        return len(A)-1
    orig=[add(('s',u),('t',v),z) for (u,v),z in zip(arcs,w)]
    for u,i in enumerate(src):add(('rs',i),('s',u),a[u])
    for v,j in enumerate(snk):add(('t',v),('rt',j),b[v])

    if not low:
        for j in range(q): add(('rt',j),('entry',),N[j])
        total_link=add(('entry',),('exit',),W)
        for i in range(p):add(('exit',),('rs',i),O[i])
        back=[];bb=[]
        counts['empty_low_peels']+=1
    else:
        Dlo=('Dlo',); Dhi=('Dhi',)
        Jnodes=[('u',j) for j in Jh]; Inodes=[('v',i) for i in Ih]
        hubs=[Dlo,Dhi]+Jnodes+Inodes; kidx={u:i for i,u in enumerate(hubs)}
        B=[(Dlo,Dhi)]+[(Dlo,('v',i)) for i in Ih]+[(('u',j),Dhi) for j in Jh]+[
            (('u',j),('v',i)) for j in Jh for i in Ih if (i,j) not in H]
        L=W-sum(N[j] for j in Jh);R=W-sum(O[i] for i in Ih)
        assert L>=tau and R>=tau
        s=[L-tau,-R+tau]+[N[j] for j in Jh]+[-O[i] for i in Ih]
        M=1+sum(abs(x) for x in s)
        f=bounded_flow(len(hubs),[(kidx[u],kidx[v],0,M) for u,v in B],s)
        f[0]+=tau
        assert f[0]>=tau
        # explicit second supply check
        net=[0]*len(hubs)
        for (u,v),z in zip(B,f): net[kidx[u]]+=z;net[kidx[v]]-=z
        assert net==[L,-R]+[N[j] for j in Jh]+[-O[i] for i in Ih]

        for j in range(q):
            add(('rt',j),('u',j) if j in Jh else ('hstart',),N[j])
        Llink=add(('hstart',),Dlo,L)
        bb=[add(u,v,z) for (u,v),z in zip(B,f)]
        Rlink=add(Dhi,('hend',),R)
        for i in range(p):
            add(('v',i) if i in Ih else ('hend',),('rs',i),O[i])
        counts['nonempty_low_peels']+=1
        if any(f[k] for k,(u,v) in enumerate(B) if u[0]=='u' and v[0]=='v'):
            counts['positive_backflow_peels']+=1
    flow=bounded_flow(len(nodes),A)
    y=[flow[k] for k in orig]
    assert all(0<=z<=t for z,t in zip(y,w))
    _,ya,yb,yO,yN,yW=data(p,q,src,snk,arcs,y)
    counts['star_audits']+=len(a)+len(b)
    for d0,x in zip(a+b,ya+yb): assert 1<=x<=d0-(tau-1)
    cy=values(bs,yO,yN,yW)
    if low:
        assert yW==flow[Llink]+sum(yN[j] for j in Jh)
        assert yW==flow[Rlink]+sum(yO[i] for i in Ih)
        assert abs(Fraction(yW)-Fraction(W,tau))<min(len(Ih),len(Jh))+1
    else:
        assert yW==flow[total_link]
        assert abs(Fraction(yW)-Fraction(W,tau))<1
    for (I,J),c0,x in zip(bs,Cvals,cy):
        counts['maximal_cut_audits']+=1
        assert 1<=x<=c0-(tau-1)
        if c0<E*tau:
            S={Dlo}|{('u',j) for j in Jh if j not in J}|{('v',i) for i in I}
            assert not any(u not in S and v in S for u,v in B)
            z=sum(flow[k] for k,(u,v) in zip(bb,B) if u in S and v not in S)
            original=sum(t for t,(u,v) in zip(f,B) if u in S and v not in S)
            assert z==x and original==c0 and flow[bb[0]]>=1
            counts['low_cut_audits']+=1
        else:
            if low:
                k=1+len(set(support)^set(I if left else J))+len(J if left else I)
            else:k=1+len(I)+len(J)
            assert c0>=k*tau
            assert abs(Fraction(x)-Fraction(c0,tau))<k
            counts['high_cut_audits']+=1
    return tau,[int(x>0) for x in y]

def gen_H(p,q,d,kind):
    if kind=='empty':return set()
    if kind=='blocks':
        return {(i,j) for b in range(min(p,q)//d) for i in range(b*d,(b+1)*d) for j in range(b*d,(b+1)*d)}
    if kind=='crown':
        return {(i,j) for b in range(min(p,q)//(d+1)) for i in range(b*(d+1),(b+1)*(d+1)) for j in range(b*(d+1),(b+1)*(d+1)) if i!=j}
    if kind=='circulant':
        n=min(p,q)
        return {(i,(i+j)%n) for i in range(n) for j in range(d)}
    allpairs=[(i,j) for i in range(p) for j in range(q)]
    rng.shuffle(allpairs)
    dr=[0]*p;dc=[0]*q;H=set()
    for i,j in allpairs:
        if dr[i]<d and dc[j]<d and rng.random()<0.8:
            H.add((i,j));dr[i]+=1;dc[j]+=1
    return H

def case(p,q,d,E,kind,mode,multi):
    assert E>2*d and min(p,q)>=E+2*d and (max(p,q)-d-E)*(E-2*d)>=d*(d+E+1)
    H=gen_H(p,q,d,kind)
    # degree check
    assert max([0]+[sum((i,j) in H for j in range(q)) for i in range(p)]+[sum((i,j) in H for i in range(p)) for j in range(q)])<=d
    bs=maximal_bicliques(p,q,H)
    src=[i for i in range(p) for _ in range(1+(rng.randrange(2) if multi else 0))]
    snk=[j for j in range(q) for _ in range(1+(rng.randrange(2) if multi else 0))]
    ns=len(src); nt=len(snk)
    arcs=[(u,v) for u,i in enumerate(src) for v,j in enumerate(snk) if (i,j) not in H]
    if not bs or mode=='dense':
        w=[rng.randrange(1,4) for _ in arcs]
        cand=[k for k,(u,v) in enumerate(arcs) if u==0]
        for k in cand:w[k]=0
        w[rng.choice(cand)]=2+rng.randrange(3)
    else:
        I,J=rng.choice(bs)
        I=set(I);J=set(J)
        # force an adversarial small biclique cut. Make same-side
        # edges heavy and only add cross edges to connect components.
        w=[]
        for u,v in arcs:
            if src[u] in I or snk[v] in J:
                w.append(rng.randrange(1,8))
            else:
                w.append(0)
        par=list(range(ns+nt))
        def find(x):
            while par[x]!=x:
                par[x]=par[par[x]];x=par[x]
            return x
        def union(x,y):
            x=find(x);y=find(y)
            if x==y:return False
            par[x]=y;return True
        for (u,v),x in zip(arcs,w):
            if x:union(u,ns+v)
        z=[k for k,x in enumerate(w) if not x]
        rng.shuffle(z)
        for k in z:
            u,v=arcs[k]
            if union(u,ns+v):w[k]=rng.randrange(1,3)
        assert len({find(x) for x in range(ns+nt)})==1
        scale=2+rng.randrange(3)
        w=[scale*x for x in w]
    initial=w[:]
    _,a,b,O,N,W=data(p,q,src,snk,arcs,w)
    tau=min(a+b+values(bs,O,N,W));assert tau>=2
    counts['cases']+=1;counts['dijoins']+=tau
    if p!=q:counts['asymmetric_cases']+=1
    if multi:counts['multicluster_cases']+=1
    counts['max_d']=max(counts['max_d'],d)
    # Full exact cut audits for all peels; forced-edge oracle at initial
    # weights only, independent biclique enumeration on every peel.
    for step in range(tau):
        t,y=one_peel(p,q,d,E,H,src,snk,arcs,w,bs,do_oracle=(step==0))
        assert t==tau-step
        assert all(0<=c<=x for c,x in zip(y,w))
        w=[x-c for x,c in zip(w,y)]
        counts['peels']+=1
    assert all(0<=c<=x for c,x in zip(w,initial))

def brute_min(n,m,arcs,w):
    # Exact predecessor-closed shores for small independent probes.
    best=10**100
    for X in range(1,(1<<(n+m))-1):
        if any((X>>(n+v))&1 and not ((X>>u)&1) for u,v in arcs):continue
        val=sum(z for (u,v),z in zip(arcs,w) if X>>u&1 and not (X>>(n+v)&1))
        best=min(best,val)
        counts['brute_shores']+=1
    return best


def adversarial_many_low(d, split):
    # A crown K_(d+1,d+1) minus its diagonal has 2^(d+1)-2
    # maximal deletion bicliques. Large diagonal weights and a small
    # set of external attachment stars make exponentially many low.
    p=q=(15*d+2)//2; E=4*d; n=d+1
    H={(i,j) for i in range(n) for j in range(n) if i!=j}
    src=list(range(p));snk=list(range(q));arcs=[(i,j) for i in src for j in snk if (i,j) not in H]
    D={}
    tau0=3
    for i in range(n):D[i,i]=13*tau0
    A=[0,1,2] if split else [1]
    B=[3,4,5] if split else [0]
    for u in range(n,p):D[u,A[(u-n)%len(A)]]=tau0
    for v in range(n,q):D[B[(v-n)%len(B)],v]=tau0
    for j in range(n):
        if (n,j) not in D:D[n,j]=tau0
    w=[D.get(e,0) for e in arcs]
    bs=maximal_bicliques(p,q,H)
    assert len(bs)==2**n-2
    _,a,b,O,N,W=data(p,q,src,snk,arcs,w)
    cs=values(bs,O,N,W)
    tau=min(a+b+cs)
    assert tau==tau0
    F=[(I,J) for (I,J),C in zip(bs,cs) if C<E*tau]
    assert len(F)>=2**(d-1) if not split else len(F)>=3
    if split:
        assert not set.intersection(*(set(I) for I,J in F))
        assert not set.intersection(*(set(J) for I,J in F))
        counts['empty_both_intersections_cases']+=1
    counts['cases']+=1;counts['dijoins']+=tau
    counts['many_low_cases']+=1
    for k in range(tau):
        t,y=one_peel(p,q,d,E,H,src,snk,arcs,w,bs,do_oracle=(k==0))
        assert t==tau-k
        w=[x-c for x,c in zip(w,y)]
        counts['peels']+=1

def overlap_sensitive_high(d):
    # Two low bicliques have a common source, disjoint sink sets,
    # source union of size 2d-1. A third disjoint Kdd is high;
    # its raw source-anchor k=4d exceeds E=4d-1.
    E=4*d-1
    q=E+2*d
    p=d+E+(d*(d+E+1)+E-2*d-1)//(E-2*d)
    I1=set(range(d)); I2={0}|set(range(d,2*d-1))
    J1=set(range(d//2)); J2=set(range(d//2,d))
    I3=set(range(2*d-1,3*d-1)); J3=set(range(d,2*d))
    H={(i,j) for I,J in ((I1,J1),(I2,J2),(I3,J3)) for i in I for j in J}
    assert max(sum(i==k for i,j in H) for k in range(p))<=d
    assert max(sum(j==l for i,j in H) for l in range(q))<=d
    src=list(range(p));snk=list(range(q))
    arcs=[(i,j) for i in src for j in snk if (i,j) not in H]
    D=Counter(); tau0=4
    for j in range(d,q): D[0,j]+=tau0
    for u in I1-{0}: D[u,sorted(J2)[u%len(J2)]]+=tau0
    for u in I2-{0}: D[u,sorted(J1)[u%len(J1)]]+=tau0
    for u in range(2*d-1,p):
        D[u,sorted(J1)[u%len(J1)]]+=tau0//2
        D[u,sorted(J2)[u%len(J2)]]+=tau0//2
    # bridge the common-source / common-sink-union cut.
    D[p-1,q-1]+=tau0
    w=[D[e] for e in arcs]; bs=maximal_bicliques(p,q,H)
    _,a,b,O,N,W=data(p,q,src,snk,arcs,w)
    cs=values(bs,O,N,W); tau=min(a+b+cs)
    assert tau==tau0
    F=[(I,J) for (I,J),C in zip(bs,cs) if C<E*tau]
    Ih=set.union(*(set(I) for I,J in F))
    assert len(Ih)==2*d-1 and not Ih&I3
    high=(tuple(sorted(I3)),tuple(sorted(J3))); assert high in bs
    assert cs[bs.index(high)]>=4*d*tau
    assert 1+len(Ih)+len(I3)+len(J3)==4*d>E
    counts['overlap_sensitive_cases']+=1
    counts['cases']+=1;counts['dijoins']+=tau;counts['asymmetric_cases']+=1
    for k in range(tau):
        t,y=one_peel(p,q,d,E,H,src,snk,arcs,w,bs,do_oracle=(k==0))
        assert t==tau-k
        w=[x-c for x,c in zip(w,y)]
        counts['peels']+=1

def main():
    # Exhaustive-shore formula on varied small cluster graphs (no use
    # of the density theorem in these probes).
    for trial in range(50):
        p=q=rng.randrange(2,5);d=rng.randrange(1,p)
        H=gen_H(p,q,d,rng.choice(['blocks','circulant','random']))
        src=[i for i in range(p) for _ in range(1+rng.randrange(2))]
        snk=[j for j in range(q) for _ in range(1+rng.randrange(2))]
        arcs=[(u,v) for u,i in enumerate(src) for v,j in enumerate(snk) if (i,j) not in H]
        w=[rng.randrange(6) for e in arcs]
        _,a,b,O,N,W=data(p,q,src,snk,arcs,w)
        assert min(a+b+values(maximal_bicliques(p,q,H),O,N,W))==brute_min(len(src),len(snk),arcs,w)

    for d in (1,2,3,4,5):
        M=d*(3*d+1); b=isqrt(4*M); b+=b*b<4*M; x=b//2; E=2*d+x; P=4*d+b
        for kind in ('empty','blocks','crown','circulant','random'):
            for mode in ('dense','low'):
                case(P,P,d,E,kind,mode,multi=(kind in ('crown','random')))
        for p,q,E in [(E+2*d,P,E),(P,E+2*d,E),(6*d,(15*d+2)//2,4*d),((15*d+2)//2,6*d,4*d)]:
            for kind in ('blocks','random'):case(p,q,d,E,kind,'low',multi=True)
        print('completed d',d,flush=True)
    # Beyond the original quadratic/subquadratic crossover, use rich
    # 2^d-2 maximal-biclique crown instances and overlap/random instances.
    for d in (6,8,11):
        for kind in ('crown','circulant','random'):
            case((15*d+2)//2,(15*d+2)//2,d,4*d,kind,'low',multi=(kind!='crown'))
        print('completed d',d,flush=True)
    for d in (2,3,5,8,11):
        adversarial_many_low(d,False)
        if d>=5:adversarial_many_low(d,True)
        print('completed many-low d',d,flush=True)
    for d in (3,5,8,11):
        overlap_sensitive_high(d)
    for d in range(1,101):
        M=d*(3*d+1); b=isqrt(4*M); b+=b*b<4*M; x=b//2
        for E,p in [(2*d+x,4*d+b),(4*d,(15*d+2)//2)]:
            t=p-d-E
            assert t>d and (E-2*d)*t>=d*(d+E+1)
            assert p<=9*d
            for k in (E+1,E+2,E+d,2*E):
                for i in (0,1,d//2,d):
                    for j in (0,d):
                        for a in (0,i//2,i):
                            s0=k-1-i-j+2*a
                            expr=s0*t+(i-a)*(p-i-k)
                            assert expr>=d*p
                            counts['integer_budget_checks']+=1
    print('PASS',dict(sorted(counts.items())))

if __name__=='__main__':
    main()
