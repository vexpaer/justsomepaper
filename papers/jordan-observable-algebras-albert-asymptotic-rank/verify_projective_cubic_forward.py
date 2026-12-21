"""Exact finite-field replay of the extremal forward cubic entries at a fixed incidence."""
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
    def complete(mate):
        left = set(range(n))-mate.keys()
        right = set(range(n))-set(mate.values())
        nbr = {u:[v for v in adj[u] if v in right] for u in left}
        assert min(map(len,nbr.values()))>=q-p-2
        assert min(len(left.intersection(adj[v])) for v in right)>=q-p-2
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
    li = next(l for l in adj[pt] if l not in baer and l != ln)
    pj = next(x for x in adj[ln] if x not in baer and x != pt)
    bi, = set(adj[li]) & baer
    line_bb, = set(adj[bi]) & set(adj[b0])
    aa, = set(adj[l0]) & set(adj[line_bb])
    ap = next(x for x in adj[l0] if x in baer and x != aa)
    zz = next(x for x in adj[l0] if x not in baer and x != pt)
    la, = set(adj[aa]) & set(adj[pj])
    high = {pt:li, pj:ln}
    low = {pt:li, pj:ln, zz:l0, aa:la}
    for l in adj[pt]:
        if l not in (ln,li,l0):
            v, = set(adj[l]) & baer
            assert v not in high and v not in low
            high[v] = l
            low[v] = l
    for x in adj[ln]:
        if x not in (pt,pj,b0):
            l, = set(adj[x]) & baer
            assert x not in high and l not in high.values()
            high[x] = l
        if x not in (pt,pj):
            l, = set(adj[x]) & set(adj[aa])
            if x != b0 and l in baer:
                l, = set(adj[x]) & set(adj[ap])
            assert x == b0 or l not in baer
            assert x not in low and l not in low.values()
            low[x] = l
    assert len(low) == len(set(low.values())) == 2*q+1
    assert len(high) == len(set(high.values())) == 2*q-2
    assert all(v in adj[x] for mat in (high,low) for x,v in mat.items())
    def count(m):
        complete(m)
        A = {x for x,l in m.items() if l in adj[pt]}
        B = {m[x] for x in adj[ln]}
        return sum(len(A.intersection(adj[l])) for l in B)
    hi,lo = count(high),count(low)
    assert hi >= p**3-3*p-2
    assert lo == p+1
    print(f"p={p}, q={q}, n={n}, forward raw high={hi}, low={lo}")

if __name__=="__main__":
    for p in (7,11):
        fixture(p)
    for s in range(6,1001):
        q=s*s; n=q*q+q+1
        assert 2*(q-s-2)**2 > 2*q+n-1
        assert 2*(q-s-2)**2-2*q-n+1 == s*s*(s*s-4*s-9)+8*s+8
    print("995 exact Hall and margin checks passed")
