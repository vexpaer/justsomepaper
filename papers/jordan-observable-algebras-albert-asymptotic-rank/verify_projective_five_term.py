"""Exact finite-field replay of the two oriented cubic and quartic spikes and a doubly low flag in one perfect matching."""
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
    planes=[(baer,baer)]
    PP=set(baer); LL=set(baer)
    for attempt in range(20000):
        cols=[tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
        dual=[cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
        if not dot(cols[0],dual[0]): continue
        Bp={image(cols,vv[k]) for k in baer}
        if Bp & PP: continue
        Bl={image(dual,vv[k]) for k in baer}
        if Bl & LL: continue
        assert len(Bp)==len(Bl)==q+p+1
        planes.append((Bp,Bl)); PP.update(Bp); LL.update(Bl)
        if len(planes)==6: break
    assert len(planes)==6, (p,len(planes))
    A=[set(z) for z in adj]
    def meet(x,y): return next(iter(A[x]&A[y]))
    cert={}; flags=[]
    for t in range(3):
        L=next(j for j in range(n) if j not in LL and j not in cert.values())
        x=next(i for i in adj[L] if i not in PP and i not in cert)
        Li=next(j for j in adj[x] if j not in LL and j!=L and j not in cert.values())
        Bp,Bl=planes[2*t+1]
        b=next(iter(A[Li]&Bp))
        y=next(i for i in adj[L] if i not in PP and i!=x and i not in cert
               and b not in A[next(iter(A[i]&Bl))])
        assert Li not in A[y]
        cert[x]=Li;cert[y]=L;flags.append((x,Li,y,L))
    mixed=flags[:]
    for _ in range(2):
        L=next(j for j in range(n) if j not in LL and j not in cert.values())
        x=next(i for i in adj[L] if i not in PP and i not in cert)
        Li=next(j for j in adj[x] if j not in LL and j!=L and j not in cert.values())
        y=next(i for i in adj[L] if i not in PP and i!=x and i not in cert)
        cert[x]=Li;cert[y]=L;mixed.append((x,Li,y,L))
    req=[]; extras={}; lows={}
    for t,(u,R,v,S) in enumerate(flags):
        for side,(x,Y) in enumerate(((u,S),(v,R))):
            Bp,Bl=planes[2*t+side]
            Lx=next(iter(A[x]&Bl)); b=next(iter(A[Y]&Bp))
            assert b not in A[Lx]
            h=[(next(iter(A[L]&Bp)),L) for L in adj[x] if L!=Lx]
            if (t,side) in ((0,0),(1,1)):
                h += [(j,next(iter(A[j]&Bl))) for j in adj[Y] if j!=b]
            else:
                z=meet(Lx,Y)
                assert z not in Bp
                c,d=sorted(A[Lx]&Bp)[:2]
                extras[c]=Lx; extras[d]=Lx; lows[(t,side)]=(Bp,Lx,Y,c,d)
                h.append((z,Lx))
                # b may be skipped; it is only one exception.
                for j in adj[Y]:
                    if j in (b,z): continue
                    line=meet(c,j)
                    if line in Bl: line=meet(d,j)
                    assert line not in Bl
                    h.append((j,line))
                assert len({i for i,_ in h})==len(h)
                assert len({j for _,j in h})==len(h)
            req.append(h)
    used=set(cert.values())
    for c,Lx in extras.items():
        line=next(j for j in adj[c] if j not in LL and j not in used)
        cert[c]=line;used.add(line)
    probes=[i for x,R,y,S in mixed[3:] for i in (x,y)]
    plines=[cert[i] for i in probes]
    ri=[0,1,2,3];ci=[4,0,3,5]; inter=[]
    for k in range(6):
        line=next(j for j in range(n) if j not in LL and j not in used
                  and all(j not in A[probes[i]] for i in range(4) if ri[i]==k))
        pt=next(i for i in adj[line] if i not in PP and i not in cert
                and all(i not in A[plines[j]] for j in range(4) if ci[j]==k))
        cert[pt]=line;used.add(line);inter.append((pt,line))
    for i in range(4):
        req.append([(v,meet(probes[i],v)) for v in adj[inter[ri[i]][1]]])
        req.append([(meet(line,plines[i]),line) for line in adj[inter[ci[i]][0]]])
    for pairs in req:
        for v,l in pairs:
            if v not in cert and l not in used:
                assert v in A[l]
                cert[v]=l;used.add(l)
    forbid=set()
    for x,Li,y,L in flags:
        forbid.update((meet(Li,g),g) for g in adj[y])
    for sp in (0,1):
        _,_,Y,_,_=lows[(2,sp)]
        for v in adj[Y]:
            if v in cert: continue
            line=next(l for l in adj[v] if l not in used and (v,l) not in forbid)
            cert[v]=line;used.add(line)
    for sp in (0,1):
        Bp,H,_,_,_=lows[(2,sp)]
        Bpts=A[H]&Bp
        for tp in (0,1):
            _,_,Y,c,d=lows[(2,tp)]
            defect=A[c] ^ {cert[v] for v in adj[Y]}
            bad=set.union(*(A[l] for l in defect)) - Bpts
            forb_lines=set.union(*(A[u] for u in Bpts)) - defect
            for u in bad-cert.keys():
                forbid.update((u,l) for l in A[u]&forb_lines)
    left=set(range(n))-cert.keys();right=set(range(n))-used
    assert len(left)==len(right)
    nbr={x:[z for z in adj[x] if z in right and (x,z) not in forbid] for x in left}
    dr=[0]*n
    for neighbors in nbr.values():
        for j in neighbors:dr[j]+=1
    assert min(map(len,nbr.values()))>=q-30*p-150
    assert min(dr[j] for j in right)>=q-30*p-150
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
        for j,c in enumerate(pair):
            if (i,j) in ((0,0),(1,1)):
                assert 4*c >= 3*p**3
            else:
                assert c <= 4*p
        assert steps[0]==2 and steps[1]<=40
        print(f"s={p} flag={i} raw cubic={pair} raw quadratic={steps} n={n}",flush=True)
    def quart(i,j):
        X={u for u,l in cert.items() if l in A[i]}
        Z={cert[u] for u in A[cert[j]]}
        v=sum(len(X&A[l])*len(Z&A[u]) for u,l in cert.items())
        return n*v-(q+1)**4
    low=[flags[-1][0],flags[-1][2]]
    arr=[quart(i,j) for i in low for j in low]
    pat=[[quart(i,j) for j in probes] for i in probes]
    assert max(map(abs,arr))<=12*n*q
    for i in range(4):
        for j in range(4):
            target=int(ri[i]==ci[j])
            assert abs(pat[i][j]-target*n*q*q)<=80*n*q
    print(f"s={p} exact centered quartic numerators at low flag: {arr}; denominator={n*q*q}",flush=True)
    return True

if __name__ == "__main__":
    for p in (11,13):
        assert fixture(p)
    for s in range(200,2001):
        q=s*s; n=q*q+q+1; d=q-30*s-150
        assert 2*d*d>2*q+n-1
    print("1801 exact Hall margins passed")
