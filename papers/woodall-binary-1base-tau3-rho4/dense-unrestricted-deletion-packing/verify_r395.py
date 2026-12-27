from collections import deque
from itertools import combinations
from random import Random

class Flow:
    def __init__(self,n): self.g=[[] for _ in range(n)]
    def add(self,u,v,c):
        e=[v,c,len(self.g[v]),c]; r=[u,0,len(self.g[u]),0]
        self.g[u].append(e); self.g[v].append(r); return e
    def run(self,s,t):
        total=0
        while True:
            lv=[-1]*len(self.g); lv[s]=0; q=deque([s])
            while q:
                u=q.popleft()
                for v,c,_,_ in self.g[u]:
                    if c>0 and lv[v]<0: lv[v]=lv[u]+1;q.append(v)
            if lv[t]<0:return total
            a=[0]*len(self.g)
            def dfs(u,f):
                if u==t:return f
                while a[u]<len(self.g[u]):
                    e=self.g[u][a[u]];v,c,r,_=e
                    if c and lv[v]==lv[u]+1:
                        z=dfs(v,min(c,f))
                        if z:
                            e[1]-=z;self.g[v][r][1]+=z;return z
                    a[u]+=1
                return 0
            while True:
                z=dfs(s,10**18)
                if not z:break
                total+=z

def circulation(nodes,arcs):
    # arcs=[(u,v,lo,hi)]; arbitrary node names
    idx={x:i for i,x in enumerate(nodes)}
    n=len(nodes);s=n;t=n+1;F=Flow(n+2); b=[0]*n; refs=[]
    for u,v,l,h in arcs:
        u,v=idx[u],idx[v]; b[u]-=l;b[v]+=l
        refs.append((F.add(u,v,h-l),l))
    demand=0
    for u,x in enumerate(b):
        if x>0:F.add(s,u,x);demand+=x
        elif x<0:F.add(u,t,-x)
    assert F.run(s,t)==demand
    ans=[l+e[3]-e[1] for e,l in refs]
    chk={u:0 for u in nodes}
    for (u,v,l,h),x in zip(arcs,ans):
        assert l<=x<=h;chk[u]-=x;chk[v]+=x
    assert all(x==0 for x in chk.values());return ans

def allsets(S):
    return [frozenset(c) for k in range(1,len(S)+1) for c in combinations(sorted(S),k)]
def bicliques(H,n):
    N=[{j for i,j in H if i==u} for u in range(n)]
    Ns=[{i for i,j in H if j==v} for v in range(n)]
    Isets=set().union(*(set(allsets(x)) for x in Ns))
    return sorted(((I,J) for I in Isets for J in allsets(set.intersection(*(N[i] for i in I)))),key=lambda x:(tuple(sorted(x[0])),tuple(sorted(x[1]))))

def peel(n,d,H,w,B):
    O=[sum(x for (i,j),x in w.items() if i==u) for u in range(n)]
    N=[sum(x for (i,j),x in w.items() if j==v) for v in range(n)]
    W=sum(O); C=lambda I,J:W-sum(O[i] for i in I)-sum(N[j] for j in J)
    tau=min(O+N+[C(I,J) for I,J in B])
    if tau<=1: return tau,{},0,0
    T=(2*d+2)*tau
    low=[(I,J) for I,J in B if C(I,J)<T]
    edges=[];nodes=set()
    def arc(u,v,x):
        edges.append((u,v,x));nodes.update([u,v])
    for (i,j),x in w.items():arc(('s',i),('t',j),x)
    original=len(edges)
    left='left';right='right';bot='bot';top='top'
    if low:
        I0=set.intersection(*(set(I) for I,J in low)); Ih=set.union(*(set(I) for I,J in low))
        J0=set.intersection(*(set(J) for I,J in low)); Jh=set.union(*(set(J) for I,J in low))
        assert I0 and J0 and len(Ih)<=d and len(Jh)<=d
        L=C(I0,Jh);R=C(Ih,J0);assert tau<=L<d*T and R>=tau
        P={i:frozenset(r for r,(I,J) in enumerate(low) if i in I) for i in Ih-I0}
        Q={j:frozenset(r for r,(I,J) in enumerate(low) if j not in J) for j in Jh-J0}
        ps=set(P.values())|set(Q.values());assert len(ps)<=2*d
        bn={bot:L,top:-R};bn.update({S:sum(N[j] for j in Q if Q[j]==S)-sum(O[i] for i in P if P[i]==S) for S in ps})
        # Every upper set is independently checked.
        ordered=list(ps)
        for bits in range(1<<len(ordered)):
            U={S for k,S in enumerate(ordered) if bits>>k&1}
            if any(S in U and V not in U and S<V for S in ps for V in ps):continue
            I=I0|{i for i in P if P[i] in U};J=J0|{j for j in Q if Q[j] not in U}
            assert all((i,j) in H for i in I for j in J)
            assert L+sum(bn[S] for S in U)==C(I,J)>=tau
        pn={bot,top}|ps
        routes=[(bot,top)]+[(bot,S) for S in ps]+[(S,top) for S in ps]+[(U,S) for U in ps for S in ps if S<U]
        # transshipment via artificial balancing root; its arcs have fixed flow.
        root='root'; aa=[(u,v,tau if (u,v)==(bot,top) else 0,W) for u,v in routes]
        for u,x in bn.items():
            if x>0:aa.append((root,u,x,x))
            if x<0:aa.append((u,root,-x,-x))
        ref=circulation(pn|{root},aa)
        for (u,v),x in zip(routes,ref):arc(u,v,x)
        arc(left,bot,L);arc(top,right,R)
        for i in range(n):arc(left if i in I0 else P[i] if i in P else right,('s',i),O[i])
        for j in range(n):arc(('t',j),right if j in J0 else Q[j] if j in Q else left,N[j])
    else:
        ps=set();arc(left,right,W)
        for i in range(n):arc(right,('s',i),O[i])
        for j in range(n):arc(('t',j),left,N[j])
    a2=[(u,v,x//tau,(x+tau-1)//tau) for u,v,x in edges]
    ref=circulation(nodes,a2)
    y=dict(zip(w,ref[:original]))
    for i in range(n):
        s=sum(x for (u,v),x in y.items() if u==i);assert 1<=s<=O[i]-tau+1
        s=sum(x for (u,v),x in y.items() if v==i);assert 1<=s<=N[i]-tau+1
    Y=sum(y.values())
    YO=[sum(x for (u,v),x in y.items() if u==i) for i in range(n)]
    YN=[sum(x for (u,v),x in y.items() if v==j) for j in range(n)]
    for I,J in B:
        z=Y-sum(YO[i] for i in I)-sum(YN[j] for j in J)
        assert 1<=z<=C(I,J)-tau+1
    return tau,{a:x-y[a] for a,x in w.items()},len(low),len(ps)

def main():
    rng=Random(395); cases=steps=cuts=lows=maxprofile=0
    for d in [1,2,3,4]:
        n=max((d+1)*(3*d+2),(2*d+6)*d+2*d+2)
        for seed in range(20):
            H={(i,j) for i in range(d) for j in range(d) if i==0 or j==0 or rng.random()<.55}
            # Add disjoint random deletion gadgets.
            for h in range(2*d, min(n,4*d),d):
                H|={(i,j) for i in range(h,h+d) for j in range(h,h+d) if rng.random()<.5}
            B=bicliques(H,n)
            # Base star construction plants a family of low cuts, with alternate dense cases.
            w={}
            def add(i,j,x):
                assert (i,j) not in H
                w[i,j]=w.get((i,j),0)+x
            if seed%2:
                for i in range(n):
                    for j in range(n):
                        if (i,j) not in H:add(i,j,rng.randrange(1,5))
            else:
                for i in range(d,n):add(i,0,rng.randrange(2,8))
                for j in range(d,n):add(0,j,rng.randrange(2,8))
                for i in range(1,d):add(i,d+rng.randrange(n-d),rng.randrange(2,8))
                for j in range(1,d):add(d+rng.randrange(n-d),j,rng.randrange(2,8))
                for _ in range(d):
                    i,j=rng.randrange(n),rng.randrange(n)
                    if (i,j) not in H:add(i,j,rng.randrange(1,5))
            # Full residual replay up to 3 rounds per example.
            prev=None
            for _ in range(3):
                tau,res,k,m=peel(n,d,H,w,B)
                if prev is not None:assert tau==prev-1
                if tau<=1:break
                prev=tau;w=res;steps+=1;cuts+=len(B)+2*n;lows+=k;maxprofile=max(maxprofile,m)
            cases+=1
    print('PASS',cases,'instances;',steps,'peels;',cuts,'cut checks;',lows,'low cuts;',maxprofile,'largest compressed profile size')
if __name__=='__main__':main()

