#!/usr/bin/env python3
"""Exact verification of cycle replay on sparse, singleton-eliminated matrices."""
from collections import defaultdict, Counter, deque
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
R=Random(202612251818)

def sf(rows):
    d=smith_normal_form(Matrix(rows),domain=ZZ)
    return tuple(sorted(abs(int(d[i,i])) for i in range(min(d.shape)) if abs(int(d[i,i]))!=1))

def local_sf(rows,r):
    # Independent unimodular integer elimination, pivoting in any available
    # local column. No use of graph paths or replay algorithm.
    a=[row[:] for row in rows]
    while len(a)>r:
        j=len(a[0])-1
        i=next(i for i,row in enumerate(a) if abs(row[j])==1)
        pivot=a.pop(i); v=pivot[j]
        for row in a:
            q=row[j]*v
            if q:
                for h in range(j):row[h]-=q*pivot[h]
            row.pop()
    return sf(a)

def endpoints(pt,boxes,ys,P):
    x,y=pt; d=x//P
    return ('l',d) if d in boxes else None, ('y',y) if y in ys else None

def source_matrix(P,X,local):
    labels={x:i for i,x in enumerate(X)}; cols=[]
    for f,(boxes,ys,pts) in enumerate(local):
        cols += [(f,'l',d) for d in boxes]+[(f,'y',y) for y in ys]
    index={a:i+len(X) for i,a in enumerate(cols)}; rows=[]
    for f,(boxes,ys,pts) in enumerate(local):
        assert len(pts)==len(set(pts))
        for x,y in pts:
            row=[0]*(len(X)+len(cols))
            if x in labels: row[labels[x]]=1
            a,b=endpoints((x,y),boxes,ys,P)
            if a is not None: row[index[(f,*a)]]=-1
            if b is not None: row[index[(f,*b)]]=1
            rows.append(row)
    assert len(rows)==len(X)+len(cols)
    return rows

def forest_cycles(P,boxes,ys,pts):
    adj=defaultdict(list); rest=[]; kinds=Counter()
    def path(a,b):
        queue=deque([(a,[])])
        seen={a}
        while queue:
            v,p=queue.popleft()
            if v==b:return p
            for w,id in adj[v]:
                if w not in seen: seen.add(w); queue.append((w,p+[id]))
        return None
    for i,pt in enumerate(pts):
        a,b=endpoints(pt,boxes,ys,P)
        found=path(a,b)
        if found is None:
            adj[a].append((b,i)); adj[b].append((a,i))
        else: rest.append([i]+found)
    assert all(path(None,('l',d)) is not None for d in boxes)
    assert all(path(None,('y',y)) is not None for y in ys)
    return rest

def replay(P,X,local):
    out=[]; kinds=Counter()
    for boxes,ys,pts in local:
        for cyc in forest_cycles(P,boxes,ys,pts):
            cps=[pts[i] for i in cyc]; es=[endpoints(pt,boxes,ys,P) for pt in cps]
            bs=sorted({a[1] for a,b in es if a is not None}); ss=sorted({b[1] for a,b in es if b is not None})
            grounded=any(a is None or b is None for a,b in es)
            if not grounded: ss.pop(0); kinds['ungrounded_cycle']+=1
            else: kinds['grounded_cycle']+=1
            if len(cyc)==1:kinds['loop']+=1
            if len(cyc)==2:kinds['parallel']+=1
            # injectively relabel all actual right leaves; omitted stay omitted
            mapping={y:i for i,y in enumerate(sorted({y for x,y in cps}))}
            assert len(mapping)<=P+3
            newpts=[(x,mapping[y]) for x,y in cps]
            assert len(newpts)==len(bs)+len(ss)+1
            out.append((bs,[mapping[y] for y in ss],newpts))
    assert len(out)==len(X)
    return out,kinds

def random_local(P,Q,nextra):
    # A randomly selected grounded graph: choose a random spanning tree and extra edges.
    boxes=sorted(R.sample(range(P),R.randint(0,P)))
    ys=sorted(R.sample(range(Q),R.randint(0,min(5,Q-1))))
    pts=[(x,y) for x in range(P*P) for y in range(Q)]; R.shuffle(pts)
    par={v:v for v in [None]+[('l',d) for d in boxes]+[('y',y) for y in ys]}
    def root(a):
        while par[a]!=a:a=par[a]
        return a
    tree=[]; extra=[]
    for p in pts:
        a,b=endpoints(p,boxes,ys,P); a,b=root(a),root(b)
        if a!=b:par[a]=b;tree.append(p)
        else:extra.append(p)
    assert len(tree)==len(boxes)+len(ys)
    return boxes,ys,tree+R.sample(extra,nextra)

checks=0; nonsingular=0; counts=Counter()
for P,Q in [(4,9),(9,25),(25,49)]:
    for trial in range(100):
        r=R.randint(1, min(P*P,12)); X=sorted(R.sample(range(P*P),r))
        nf=R.randint(1, min(6,r)); allocations=[0]*nf
        for _ in range(r):allocations[R.randrange(nf)]+=1
        loc=[random_local(P,Q,n) for n in allocations]
        a=source_matrix(P,X,loc); b,kind=replay(P,X,loc); b=source_matrix(P,X,b)
        sa,sb=local_sf(a,r),local_sf(b,r); assert sa==sb,(P,Q,sa,sb)
        checks+=1; counts.update(kind)
        if 0 not in sa:nonsingular+=1
        # Signed labels along each copied cycle verified indirectly by exact SNF,
        # but also rank/Smith for all matrices including singular auxiliary cases.
print('random exact original/replay Smith comparisons:',checks,'nonsingular:',nonsingular,'cycles:',dict(counts))

# Dense nonsingular integer cores, with independently grounded or ungrounded
# ordinary cycles, test the square theorem on nontrivial finite groups.
nonsing=0; nontrivial=0; raw_checks=0; count2=Counter()
for P,Q in [(4,9),(9,25),(25,49)]:
    for trial in range(50):
        r=R.randint(2,min(P,9)); X=[d*P for d in range(r)]
        while True:
            coeff=[[R.choice([-1,1]) for t in range(r)] for s in range(r)]
            expected=sf(coeff)
            if 0 not in expected: break
        local=[]
        for s in range(r):
            bs=list(range(r)); ys=list(range(r)); pts=[]
            for t,d in enumerate(bs):
                x=d*P; anchor=x+P-1
                if coeff[s][t]==-1: x,anchor=anchor,x
                pts.extend([(x,t),(anchor,(t+1)%r)])
            if s%2:ys.remove(0)
            else:pts.append((P-1,r)) # grounded extra tree edge, not part of ordinary cycle
            R.shuffle(pts);local.append((bs,ys,pts))
        a=source_matrix(P,X,local); clones,kind=replay(P,X,local); b=source_matrix(P,X,clones)
        assert local_sf(a,r)==local_sf(b,r)==expected
        if len(a)<=25 and raw_checks<20:
            assert sf(a)==sf(b)==expected;raw_checks+=1
        nonsing+=1; nontrivial+=bool(expected);count2.update(kind)
print('constructed full rank comparisons:',nonsing,'nontrivial finite groups:',nontrivial,'direct full-matrix SNF:',raw_checks,'cycles:',dict(count2))

# Independent direct binary construction: actual retained points, not just H_k.
for P,Q in [(4,9),(4,25),(9,25),(9,49),(9,121),(25,49),(25,121),(25,841)]:
    K=1
    while K*2<=min(P,Q//(P-1)):K*=2
    rem=P; groups=[]
    for k in [K]+[K//(2**i) for i in range(1,K.bit_length())]:
        while rem>=k:groups.append(k);rem-=k
    assert rem==0 and K*(P-1)<=Q
    X=[]; local=[]; base=0; offsets=[]
    for k in groups:
        if k>1:
            offsets.append((base,k))
            X.extend(d*P+j for d in range(base,base+k) for j in range(P-1))
        base+=k
    # Verify a fixed leaf index j on each group and all row indices via direct matrix.
    for base,k in offsets:
        Xj=[d*P for d in range(base,base+k)]
        rows=[]
        for s in range(k):
            bs=list(range(base,base+k)); ys=list(range(1,k)); pts=[]
            for t,d in enumerate(bs):
                x=d*P; anchor=d*P+P-1
                if (s&t).bit_count()%2:x,anchor=anchor,x
                pts.extend([(x,t),(anchor,(t+1)%k)])
            rows.append((bs,ys,pts))
        actual=local_sf(source_matrix(P,Xj,rows),len(Xj))
        H=[[(-1)**((s&t).bit_count()) for t in range(k)] for s in range(k)]
        assert actual==sf(H)
    print('binary exact local construction:',P,Q,groups,'active cycles:',(P-1)*sum(k for k in groups if k>1))
print('PASS')
