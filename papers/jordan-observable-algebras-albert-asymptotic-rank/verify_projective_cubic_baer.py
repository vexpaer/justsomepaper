"""Exact finite-field replay of the Baer subplane cubic diagonal obstruction."""
from collections import deque

def fixture(p):
    q = p*p
    nr = next(a for a in range(2,p) if all(a != x*x % p for x in range(p)))
    add = [[(a%p+b%p)%p + p*((a//p+b//p)%p) for b in range(q)] for a in range(q)]
    mul = [[(a%p*(b%p)+nr*(a//p)*(b//p))%p + p*((a%p*(b//p)+(a//p)*(b%p))%p)
            for b in range(q)] for a in range(q)]
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    inv = [0]+[row.index(1) for row in mul[1:]]
    def norm(v):
        a = inv[next(a for a in v if a)]
        return tuple(mul[a][b] for b in v)
    vv = [(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    idx = {v:i for i,v in enumerate(vv)}
    n = len(vv)
    def incident(l):
        i = next(i for i in range(3) if l[i])
        j,k = [j for j in range(3) if j != i]
        for u,v in [(1,t) for t in range(q)]+[(0,1)]:
            w = [0]*3
            w[j],w[k] = u,v
            w[i] = neg[mul[inv[l[i]]][add[mul[l[j]][u]][mul[l[k]][v]]]]
            yield idx[norm(w)]
    adj = [list(incident(v)) for v in vv]
    baer = {i for i,v in enumerate(vv) if max(v)<p}
    pt, ln = idx[(1,p,0)],idx[(1,inv[neg[p]],0)]
    assert pt in adj[ln] and pt not in baer and ln not in baer
    l0, = set(adj[pt]) & baer
    b0, = set(adj[ln]) & baer
    mate = {pt:ln}
    for l in adj[pt]:
        if l not in (ln,l0):
            v, = set(adj[l]) & baer
            assert v not in mate
            mate[v] = l
    for v in adj[ln]:
        if v not in (pt,b0):
            l, = set(adj[v]) & baer
            assert v not in mate and l not in mate.values()
            mate[v] = l
    assert len(mate)==2*q-1 and len(set(mate.values()))==len(mate)
    chosen_p = {v for v,l in mate.items() if v in baer}
    chosen_l = {l for v,l in mate.items() if l in baer}
    assert len(chosen_p)==len(chosen_l)==q-1
    assert sum(len(chosen_p.intersection(adj[l])) for l in chosen_l)==p**3-p
    def complete(mate):
        left = set(range(n))-mate.keys()
        right = set(range(n))-set(mate.values())
        nbr = {u:[v for v in adj[u] if v in right] for u in left}
        assert min(map(len,nbr.values()))>=q-p-1
        assert min(len(left.intersection(adj[v])) for v in right)>=q-p-1
        # Independent augmenting-path verification, preserving every forced edge.
        m,r = {},{}
        for u in left:
            todo=deque([u]); seen={u}; parent={}
            while todo:
                x=todo.popleft()
                for v in nbr[x]:
                    if v in parent:
                        continue
                    parent[v]=x
                    if v not in r:
                        break
                    if r[v] not in seen:
                        seen.add(r[v]);todo.append(r[v])
                else:
                    continue
                if v not in r:
                    break
            else:
                raise AssertionError("No augmenting path")
            while True:
                x=parent[v]
                old=m.get(x)
                m[x]=v;r[v]=x
                if old is None:
                    break
                v=old
        mate.update(m)
        assert len(set(mate.values()))==len(mate)==n
    high_forced=mate.copy()
    complete(mate)
    px={x for x,l in mate.items() if l in adj[pt]}
    ly={mate[y] for y in adj[ln]}
    cubic=sum(len(px.intersection(adj[l])) for l in ly)
    assert cubic>=p**3-p
    scaled_num=n*cubic-(q+1)**3
    assert 0<scaled_num<=n*p**3
    lp = next(l for l in range(n) if l not in adj[pt])
    r0, = set(adj[lp]).intersection(adj[ln])
    pp = next(x for x in adj[lp] if x != r0)
    low = {pt:ln}
    for l in adj[pt]:
        if l != ln:
            x, = set(adj[l]).intersection(adj[lp])
            low[x] = l
    for x in adj[ln]:
        if x != pt:
            l, = set(adj[x]).intersection(adj[pp])
            assert x not in low and l not in low.values()
            low[x] = l
    assert len(low)==len(set(low.values()))==2*q+1
    complete(low)
    plow={x for x,l in low.items() if l in adj[pt]}
    llow={low[x] for x in adj[ln]}
    cubic_low=sum(len(plow.intersection(adj[l])) for l in llow)
    assert cubic_low==2*q
    if p>=6:
        p2 = next(x for x in range(n) if x not in baer and x not in adj[ln])
        l2 = next(l for l in adj[p2] if l not in baer and l not in adj[pt])
        bad_lines = (set(adj[p2]) & baer) | (set(adj[p2]) & set(adj[pt])) | {ln,l2}
        bad_points = set().union(*(set(adj[l]) for l in bad_lines))
        pp2 = next(x for x in range(n) if x not in baer and x not in bad_points)
        l2p = next(l for l in adj[pp2] if l not in baer and l not in adj[p2]
                   and l not in adj[pt] and not (set(adj[l]).intersection(adj[l2]) & (baer | set(adj[ln]))))
        together = high_forced.copy()
        high_lines = set(together.values())
        request={p2:l2}
        for l in adj[p2]:
            if l!=l2:
                x,=set(adj[l]).intersection(adj[l2p])
                request[x]=l
        for x in adj[l2]:
            if x!=p2:
                l,=set(adj[x]).intersection(adj[pp2])
                request[x]=l
        assert len(request)==len(set(request.values()))==2*q+1
        take={x:l for x,l in request.items() if x not in together and l not in high_lines}
        assert len(request)-len(take)<=8 and take[p2]==l2
        assert pp2 in take and l2p in take.values()
        together.update(take)
        complete(together)
        def cubic_at(x,l):
            xx={a for a,b in together.items() if b in adj[x]}
            ll={together[a] for a in adj[l]}
            return sum(len(xx.intersection(adj[b])) for b in ll)
        hi,lo=cubic_at(pt,ln),cubic_at(p2,l2)
        assert hi>=p**3-p and lo<=2*q+96 and hi>lo
        print(f"same matching p={p}: high N³={hi}, low N³={lo}; lost {len(request)-len(take)} forced edges")
    print(f"p={p}, q={q}, n={n}, (N^3)_ii={cubic}, centered ratio={scaled_num}/{n*p**3}, contrasting cubic={cubic_low}")

if __name__=="__main__":
    for p in (5,7,11):
        fixture(p)
    for s in range(5,501):
        q=s*s; n=q*q+q+1
        assert 2*(q-s-1)**2 > 2*q+n-1
    for s in range(6,501):
        q=s*s;n=q*q+q+1
        assert 2*(q-s-3)**2 > 2*q+n-1
    print("991 independent integer Hall bound checks passed")
