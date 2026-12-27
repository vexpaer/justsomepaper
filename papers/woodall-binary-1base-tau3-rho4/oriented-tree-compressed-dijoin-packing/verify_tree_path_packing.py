import random
from collections import defaultdict
from itertools import product
from fractions import Fraction
from collections import deque

class Dinic:
    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        if cap <= 0:
            return None
        fwd = [v, cap, len(self.adj[v])]
        rev = [u, 0, len(self.adj[u])]
        self.adj[u].append(fwd)
        self.adj[v].append(rev)
        return (u, len(self.adj[u]) - 1)

    def bfs(self, s, t):
        level = [-1] * self.n
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in self.adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        self.level = level
        return level[t] >= 0

    def dfs(self, u, t, f, it):
        if u == t:
            return f
        while it[u] < len(self.adj[u]):
            e = self.adj[u][it[u]]
            v, cap, rev_idx = e
            if cap > 0 and self.level[v] == self.level[u] + 1:
                pushed = self.dfs(v, t, min(f, cap), it)
                if pushed > 0:
                    e[1] -= pushed
                    self.adj[v][rev_idx][1] += pushed
                    return pushed
            it[u] += 1
        return 0

    def max_flow(self, s, t):
        flow = 0
        while self.bfs(s, t):
            it = [0] * self.n
            while True:
                pushed = self.dfs(s, t, 10**18, it)
                if pushed == 0:
                    break
                flow += pushed
        return flow

    def reachable_from(self, s):
        vis = [False] * self.n
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in self.adj[u]:
                if cap > 0 and not vis[v]:
                    vis[v] = True
                    q.append(v)
        return vis



def bounded_path_flow(S,P,lo,hi,lower,upper,sn):
    d=Dinic(sn+2);bal=[0]*sn; ptrs=[]
    def add(u,v,a,b):
        assert 0<=a<=b
        bal[u]-=a;bal[v]+=a
        return d.add_edge(u,v,b-a),a,b-a
    for j,(a,b) in enumerate(S):add(a,b,lower[j],upper[j])
    for j,(a,b,route) in enumerate(P):ptrs.append(add(b,a,lo[j],hi[j]))
    need=0
    for i,b in enumerate(bal):
        if b>0:d.add_edge(sn,i,b);need+=b
        elif b<0:d.add_edge(i,sn+1,-b)
    assert d.max_flow(sn,sn+1)==need
    return [a+(cap-d.adj[ptr[0]][ptr[1]][1] if ptr is not None else 0) for ptr,a,cap in ptrs]

def compressed(S,P,m,sn):
    q=len(m)
    def A(x):return [sum(x[i] for i,p in enumerate(P) if e in p[2]) for e in range(len(S))]
    tau=min(A(m))
    if tau==0:return 0,0
    y=[min(Fraction(v,tau),1) for v in m]
    # unnormalized rational face decomposition
    coeff=[];rem=Fraction(1);u=y
    for _ in range(q+1):
        Au=A(u)
        v=bounded_path_flow(S,P,[int(a==1) for a in u],[int(a>0) for a in u],
          [1]*len(S),[1 if a==1 else q for a in Au],sn)
        if v==u:
            coeff.append((rem,v));break
        Av=A(v);ratios=[]
        for a,b in zip(u,v):
            if b>0:ratios.append(a/b)
            if b<1:ratios.append((1-a)/(1-b))
        for a,b in zip(Au,Av):
            if b>1:ratios.append((a-1)/(b-1))
        lam=min(ratios)
        assert 0<lam<1
        coeff.append((rem*lam,v));rem*=1-lam
        u=[(a-lam*b)/(1-lam) for a,b in zip(u,v)]
    else:raise AssertionError("face decomposition too long")
    assert sum(a for a,v in coeff)==1
    assert all(sum(a*v[j] for a,v in coeff)==y[j] for j in range(q))
    n=[int(tau*a) for a,v in coeff]
    residual=[m[j]-sum(b*v[j] for b,(a,v) in zip(n,coeff)) for j in range(q)]
    t=tau-sum(n)
    assert min(residual)>=0 and min(A(residual))>=t and 0<=t<len(coeff)
    while t:
        L=A(residual)
        v=bounded_path_flow(S,P,[a//t for a in residual],[(a+t-1)//t for a in residual],
            [a//t for a in L],[(a+t-1)//t for a in L],sn)
        assert min(A(v))>=1
        residual=[a-b for a,b in zip(residual,v)];t-=1
        assert min(residual)>=0 and min(A(residual))>=t
    return len(coeff), tau

def case(n, rng):
    t=[(i,rng.randrange(i)) for i in range(1,n)]
    t=[(v,u) if rng.randrange(2) else (u,v) for u,v in t]
    sizes=[rng.randrange(1,3) for _ in range(n)]
    nodes=[(r,i) for r in range(n) for i in range(sizes[r])]
    idx={x:i for i,x in enumerate(nodes)}
    N=len(nodes)
    adj=defaultdict(list)
    for u,v in t: adj[u].append(v)
    route={}
    def dfs(u,v,p):
        for z in adj[v]:
            route[u,z]=p+[z]
            dfs(u,z,p+[z])
    for u in range(n):dfs(u,u,[u])
    arcs=[]
    for (r,s),p in route.items():
        for x in range(sizes[r]):
            for y in range(sizes[s]):
                if len(p)==2 or rng.random()<.5:
                    arcs.append((idx[r,x],idx[s,y],rng.randrange(5),p))
    # build lifted tree
    sn=0
    def fresh():
        nonlocal sn
        x=sn;sn+=1;return x
    rin={r:fresh() for r in range(n)}
    rout={}
    leaf={}
    split=[]
    for r in range(n):
        indeg=any(v==r for u,v in t);outdeg=any(u==r for u,v in t)
        rout[r]=fresh() if indeg and outdeg else rin[r]
        if indeg and outdeg: split.append((rin[r],rout[r]))
        if not indeg or not outdeg:
            for x in range(sizes[r]):
                l=fresh();leaf[r,x]=l
                split.append((l,rin[r]) if not indeg else (rout[r],l))
    S=[(rout[r],rin[s]) for r,s in t]+split
    si={e:i for i,e in enumerate(S)}
    # Expand weights here solely for independent small test.
    incoming=defaultdict(list);outgoing=defaultdict(list)
    copies=[]
    for u,v,w,p in arcs:
        for _ in range(w):
            i=len(copies);copies.append((u,v,p))
            incoming[v].append(i);outgoing[u].append(i)
    following={};previous=set()
    for x in range(N):
        for a,b in zip(incoming[x],outgoing[x]):
            following[a]=b;previous.add(b)
    paths=[]
    for i in range(len(copies)):
        if i in previous:continue
        cp=[i]
        while cp[-1] in following:cp.append(following[cp[-1]])
        u=copies[cp[0]][0];v=copies[cp[-1]][1]
        start=leaf.get(nodes[u],rout[nodes[u][0]])
        end=leaf.get(nodes[v],rin[nodes[v][0]])
        tree_route=[]
        def find(x, target):
            if x==target:return True
            for (a,b),j in si.items():
                if a==x:
                    tree_route.append(j)
                    if find(b,target):return True
                    tree_route.pop()
            return False
        assert find(start,end)
        paths.append((start,end,cp,set(tree_route)))
    load=[sum(j in p[3] for p in paths) for j in range(len(S))]
    groups={}
    for a,b,cp,route in paths:
        key=(a,b,tuple((copies[c][0],copies[c][1]) for c in cp))
        if key not in groups:groups[key]=[(a,b,route),0]
        groups[key][1]+=1
    P=[v[0] for v in groups.values()];m=[v[1] for v in groups.values()]
    compressed(S,P,m,sn)
    h,cap=compressed(S,P,[v*10**12 for v in m],sn)
    assert cap==10**12*min(load)
    dicuts=[]
    for mask in range(1,(1<<N)-1):
        inside=lambda x: (mask>>x)&1
        if any(not inside(u) and inside(v) for u,v,w,p in arcs):continue
        crossed={i for i,(u,v,p) in enumerate(copies) if inside(u) and not inside(v)}
        assert any(all(not(j in p[3]) or any(i in crossed for i in p[2]) for p in paths) for j in range(len(S)))
        dicuts.append(crossed)
    tau=min(map(len,dicuts))
    assert tau==min(load)
    if tau==0:return len(dicuts),0
    # integral bounded circulation; directly verify original cuts after selection.
    for k in range(1,tau+1):
        d=Dinic(sn+2);balance=[0]*sn;ptrs=[]
        def add(u,v,a,b):
            balance[u]-=a;balance[v]+=a
            ptr=d.add_edge(u,v,b-a)
            return (ptr,a,b-a)
        for j,(a,b) in enumerate(S):
            add(a,b,k*load[j]//tau,(k*load[j]+tau-1)//tau)
        for a,b,cp,jset in paths:ptrs.append(add(b,a,k//tau,(k+tau-1)//tau))
        sup=sn; sink=sn+1; need=0
        for i,b in enumerate(balance):
            if b>0:d.add_edge(sup,i,b);need+=b
            elif b<0:d.add_edge(i,sink,-b)
        assert d.max_flow(sup,sink)==need
        selected=set()
        for (ptr,lo,cap),p in zip(ptrs,paths):
            val=lo+(cap-d.adj[ptr[0]][ptr[1]][1] if ptr is not None else 0)
            if val:selected.update(p[2])
        for cut in dicuts:
            assert len(cut&selected)>=k
            assert len(cut-selected)>=tau-k
    return len(dicuts),tau

rng=random.Random(440)
cuts=nonzero=0
for i in range(250):
    c,t=case(rng.randrange(2,7),rng)
    cuts+=c; nonzero+=bool(t)
print(f'250 random oriented trees, {cuts} actual dicuts, {nonzero} positive-tau instances: all exact checks passed (including compressed packing at original and trillion-fold weights)')
