"""Independent exact audit (no imports of original solver)."""
from itertools import product
from random import Random
from collections import Counter
rng=Random(36120261224)
checks=Counter()
def run(k,sizes,bridges,trials):
    # Blocks alternate X,Y on cycle; attached vertices parity determined by edge.
    ed=[(2*i,2*i+1,'E',i) for i in range(k)]+[(2*i,(2*i-1)%(2*k),'O',i) for i in range(k)]
    sides={j:j%2 for j in range(2*k)}
    for j,(a,b) in enumerate(bridges):
        assert (a in sides) != (b in sides)
        if a not in sides:sides[a]=1-sides[b]
        else:sides[b]=1-sides[a]
        if sides[a]:a,b=b,a
        ed.append((a,b,'B',j))
    verts=[(a,i) for a,n in enumerate(sizes) for i in range(n)]
    n=len(verts)
    arcs=[(verts.index((a,i)),verts.index((b,j)),lab,num) for a,b,lab,num in ed for i in range(sizes[a]) for j in range(sizes[b])]
    m=len(arcs)
    star=[tuple(i for i,(a,b,_,_) in enumerate(arcs) if a==v or b==v) for v in range(n)]
    O=[tuple(i for i,(_,_,lab,num) in enumerate(arcs) if lab=='O' and num==j) for j in range(k)]
    E=[tuple(i for i,(_,_,lab,num) in enumerate(arcs) if lab=='E' and num==j) for j in range(k)]
    B=[tuple(i for i,(_,_,lab,num) in enumerate(arcs) if lab=='B' and num==j) for j in range(len(bridges))]
    gen=set(star+B+[tuple(sorted(x+y)) for x in O for y in E])
    cuts=set()
    for mask in range(1,1<<n):
        if any(not(mask>>a&1) and mask>>b&1 for a,b,_,_ in arcs):continue
        cut=tuple(i for i,(a,b,_,_) in enumerate(arcs) if mask>>a&1 and not(mask>>b&1))
        if cut:cuts.add(cut)
    assert gen<=cuts
    assert all(any(set(g)<=set(c) for g in gen) for c in cuts)
    checks['graphs']+=1;checks['dicuts']+=len(cuts)
    def W(w,r):return sum(w[j] for j in r)
    for trial in range(trials):
        # positive weights permit p*,q* >=1; random zero weights also retained.
        w=tuple(rng.randrange(1,3) if trial%2 else rng.randrange(3) for _ in arcs)
        p=min(W(w,r) for r in O);q=min(W(w,r) for r in E)
        tau=min(W(w,r) for r in cuts)
        for p0 in range(1,p+1):
            for q0 in range(1,q+1):
                if p0+q0>tau:continue
                rows=star+B; upper=[W(w,r)-q0 for r in rows]
                best=None; mins=0
                # exact enumerate all capacities, then check EVERY tied minimizer.
                for y in product(*(range(a+1) for a in w)):
                    if not all(p0<=W(y,r)<=u for r,u in zip(rows,upper)):continue
                    cost=sum(W(y,r) for r in E)-sum(W(y,r) for r in O)
                    if best is not None and cost>best:continue
                    good=all(W(y,r)>=p0 for r in O) and all(W(w,r)-W(y,r)>=q0 for r in E)
                    if best is None or cost<best:best=cost;mins=1;allgood=good
                    else:mins+=1;allgood &=good
                assert best is not None and allgood,(k,sizes,bridges,w,p0,q0)
                checks['split targets']+=1;checks['optimal minimizers']+=mins
for k,s,b,t in [
 (2,[1]*4,[],50),
 (3,[2,1,1,1,1,1],[],50),
 (4,[1]*8,[],50),
 (3,[1]*10,[(0,6),(6,7),(1,8),(8,9)],40),
 (2,[2,1,1,1,1,1],[(0,4),(4,5)],40),
 (2,[1,1,1,1,2,1,1],[(0,4),(4,5),(5,6)],30),
 (3,[1]*8,[(0,6),(1,7)],50),
]:run(k,s,b,t)
print(dict(checks))
