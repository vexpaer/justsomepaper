"""Exact finite-field replay of the both oriented cubic spikes in one perfect matching."""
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
    from random import Random
    rng = Random(p)
    def dot(x,y):
        return add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]]
    def cross(x,y):
        return tuple(add[mul[x[(i+1)%3]][y[(i+2)%3]]]
                        [neg[mul[x[(i+2)%3]][y[(i+1)%3]]]] for i in range(3))
    def image(cols,v):
        return idx[norm(tuple(dot(row,v) for row in zip(*cols)))]
    for attempt in range(1000):
        cols = [tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
        dual = [cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
        if not dot(cols[0],dual[0]):
            continue
        baer2p={image(cols,vv[k]) for k in baer}
        baer2l={image(dual,vv[k]) for k in baer}
        if not (baer2p & baer or baer2l & baer):
            break
    else:
        raise AssertionError("Second subplane not located")
    Pbad=baer|baer2p; Lbad=baer|baer2l
    assert len(baer2p)==len(baer2l)==p*p+p+1
    A=[set(z) for z in adj]
    def meet(x,y): return next(iter(A[x]&A[y]))
    cert={}
    flags=[]
    for i in range(2):
        L=next(y for y in range(n) if y not in Lbad and y not in cert.values())
        x=next(v for v in adj[L] if v not in Pbad and v not in cert)
        Li=next(y for y in adj[x] if y not in Lbad and y!=L and y not in cert.values())
        b=next(iter(A[Li]&baer2p))
        y=next(v for v in adj[L] if v not in Pbad and v!=x and v not in cert
               and (i==0 or b not in A[next(iter(A[v]&baer2l))]))
        cert[x]=Li; cert[y]=L;flags.append((x,Li,y,L))
    high=[]
    low=[]
    (x,E,y,F),(u,G,v,H)=flags
    for x,L,baerp,baerl in [(x,F,baer,baer),(v,G,baer2p,baer2l)]:
        h=[]
        for j in adj[x]:
            if j not in baerl and j not in cert.values():
                h.append((next(iter(A[j]&baerp)),j))
        for j in adj[L]:
            if j not in baerp and j not in cert:
                h.append((j,next(iter(A[j]&baerl))))
        high.append(h)
    extra_pts=set()
    extra_lns=set()
    orig_p=set(cert); orig_l=set(cert.values())
    for x,L in [(y,E),(u,H)]:
        M=next(j for j in range(n) if j not in (Lbad|orig_l|extra_lns) and j not in A[x])
        w=next(j for j in range(n) if j not in (Pbad|orig_p|extra_pts|A[M]|A[L]))
        extra_pts.add(w);extra_lns.add(M)
        h=[]
        for g in adj[x]:
            if g not in orig_l:
                h.append((meet(g,M),g))
        for g in adj[L]:
            if g not in orig_p:
                h.append((g,meet(g,w)))
        low.append(h)
    for M in extra_lns:
        g=next(j for j in adj[M] if j not in cert and j not in extra_pts)
        cert[g]=M
    for w in extra_pts:
        g=next(j for j in adj[w] if j not in cert.values())
        cert[w]=g
    used=set(cert.values())
    def append_pairs(pairs):
        for v,l in pairs:
            if v not in cert and l not in used:
                assert v in A[l]
                cert[v]=l;used.add(l)
    for pairs in high+low:
        append_pairs(pairs)
    forbid=set()
    for x,Li,y,L in flags:
        forbid.update((meet(Li,g),g) for g in adj[y])
    left=set(range(n))-cert.keys();right=set(range(n))-used
    assert len(left)==len(right)
    nbr={x:[z for z in adj[x] if z in right and (x,z) not in forbid] for x in left}
    dr=[0]*n
    for neighbors in nbr.values():
        for j in neighbors:dr[j]+=1
    assert min(map(len,nbr.values()))>=q-2*p-17
    assert min(dr[j] for j in right)>=q-2*p-17
    m,r={},{}
    for x in left:
        todo=deque([x]);seen={x};parent={}
        while todo:
            u=todo.popleft()
            for j in nbr[u]:
                if j not in parent:
                    parent[j]=u
                    if j not in r:
                        break
                    if r[j] not in seen:
                        seen.add(r[j]);todo.append(r[j])
            else:
                continue
            if j not in r:
                break
        else:
            raise AssertionError("No completion")
        while True:
            u=parent[j];old=m.get(u);m[u]=j;r[j]=u
            if old is None:break
            j=old
    cert.update(m)
    assert len(cert)==len(set(cert.values()))==n
    def count(x,L):
        X={t for t,l in cert.items() if l in A[x]}
        Y={cert[t] for t in A[L]}
        return sum(len(X&A[l]) for l in Y)
    for i,(x,Li,y,L) in enumerate(flags):
        pair=count(x,L),count(y,Li)
        steps=sum(cert[t] in A[x] for t in A[L]),sum(cert[t] in A[y] for t in A[Li])
        assert pair[i] >= p**3-100*(p+1) and pair[1-i]< 110*q
        assert steps[0]==2 and steps[1]<=16
        print(f"s={p} flag={i} raw cubic={pair} raw quadratic={steps} n={n}")
    return True

if __name__ == "__main__":
    for p in (11,17):
        assert fixture(p)
    for s in range(14,2001):
        q=s*s; n=q*q+q+1; d=q-2*s-17
        assert 2*d*d-2*q-n+1==s*s*(s*s-8*s-63)+136*s+578>0
    print("1987 exact Hall margins passed")
