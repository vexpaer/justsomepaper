from itertools import combinations,product
from collections import Counter
def mask(s):return sum(1<<i for i in s)
def submask(a,b):return a&b==a
# Independent H14 reconstruction and all old basis candidates
H=[(e,7+i) for e,(a,b) in enumerate([(0,2),(1,2),(2,3),(0,1),(0,3),(1,3)],1) for i in (a,b)]
Hsub=H[:]
H += [(0,11),(0,12),(0,13),(11,1),(11,6),(12,2),(12,5),(13,3),(13,4)]
assert all(sum(v in e for e in H)==3 for v in range(14))
edges=list(map(mask,H)); C=mask([11,12,13]); CH={mask(x) for x in [(0,1,4,5),(0,2,4,6),(0,1,2,3),(0,3,5,6)]}
bl={b:[] for b in map(mask,combinations(range(7),4))}
for A in range(1,(1<<14)-1):
    f=sum(submask(e,A) for e in edges)-A.bit_count()-(A&C).bit_count()
    for B in bl:
        if (B&A).bit_count()<=f:bl[B].append((A,f))
assert {B for B,v in bl.items() if v}==CH
assert all(len(bl[b])==1 and bl[b][0][1]==0 for b in CH)
Us=[bl[b][0][0] for b in sorted(CH)]
assert all(sum(submask(mask(e),U) for U in Us)==2 for e in Hsub)
valid=[]
for pair in map(mask,combinations(range(14),2)):
    cover=[e for e in Hsub if all(not submask(mask(e),U) or submask(pair,U) for U in Us)]
    if cover:
        assert pair&mask(range(7,11)) and len(cover)<=2
        valid.append(pair)
assert len(valid)==18
print('H14: 573,370 strict subset/basis comparisons; exactly 4 unique zero-slack blockers, 12 edges each in 2 blockers, 18 pairs.')
# Cube: explicit independent reconstruction of source-index, sink-neighborhood and coloring.
E=[(u,u^(1<<b)) for u in range(8) for b in range(3) if u<(u^(1<<b))]
P=[(0,1),(2,3),(4,5),(6,7)]
T=[[i for i,e in enumerate(E) if v in e] for v in (0,3,5,6)]
K=[(1,0,2),(1,2,0),(0,1,2),(2,0,1),(1,0,2),(0,1,2),(1,0,2),(0,1,2),(2,0,1),(2,1,0),(1,2,0),(2,0,1),(2,0,1),(1,2,0),(0,2,1),(1,2,0)]
expected={mask(x) for x in [(0,1,2,3),(0,1,4,5),(2,3,6,7),(4,5,6,7)]}
def graph(k):
    m=k-2; arcs=[]
    for j,(u,v) in enumerate(P):
        cu,cv,cz=K[12+j]
        C=[cu,*range(3,k),cv,cz]
        z=[8+m*j+q for q in range(m)]
        for t in T[j]:
            a,b,h=K[t]
            # Old row colors determine whether C index q or q+1 is needed,
            # or the remaining-row old color followed by new colors.
            extra=[C[q] for q in range(m)] if h==cu else ([C[q+1] for q in range(m)] if h==cv else [h,*range(3,k)])
            arcs.append(tuple(zip([*E[t],*z],[a,b,*extra])))
        for r in range(m):
            arcs.append(tuple(zip([u,v,*z],[C[r],C[r+1],*[C[(r+2+q)%k] for q in range(m)]])))
    return arcs
def check_cut(arcs,src,k):
    colors=0
    for nbr in arcs:
        inc=[(s,c) for s,c in nbr if src>>s&1]
        if len(inc)<k:
            for _,c in inc: colors|=1<<c
    return colors==(1<<k)-1
for k in range(3,11):
    m=k-2
    arcs=graph(k)
    assert len(arcs)==4*(k+1)
    assert all(len(set(s for s,c in a))==k and set(c for s,c in a)==set(range(k)) for a in arcs)
    sc=[set() for _ in range(4*k)]
    for a in arcs:
        for s,c in a: sc[s].add(c)
    assert all(c==set(range(k)) for c in sc)
    if k<=4:
        for s in range(1,(1<<(4*k))-1): assert check_cut(arcs,s,k),(k,s)
    else:
        # Each partial block already covers all colors by its selected source.
        # Reduced full/empty cases enumerated independently.
        for A,j in product(range(256),range(16)):
            if (A,j) in [(0,0),(255,15)]:continue
            U=A
            for b in range(4):
                if j>>b&1: U|=((1<<m)-1)<<(8+m*b)
            assert check_cut(arcs,U,k),(k,A,j)
    # Direct independent discrepancy for each reduced old+extra shore.
    nb=set()
    for b in map(mask,combinations(range(8),4)):
        for A,j in product(range(256),range(16)):
            if (A,j) in [(0,0),(255,15)]:continue
            U=A
            for l in range(4):
                if j>>l&1: U|=((1<<m)-1)<<(8+m*l)
            f=sum(all(U>>s&1 for s,c in a) for a in arcs)-U.bit_count()
            if (b&A).bit_count()<=f:
                nb.add(b);break
    assert nb==expected
    print(f'Cube k={k}: complete exact reduced basis/cut checks, including full source subsets for k=3,4.')
# Every pair of CH nonbases after deletion of e has intersection 2,
# and exactly two CHs remain. This is the same isomorphism invariant
# as dual of S8 contraction at 1 (complement CHs that contain 1).
S8=[{0,1,4,5},{0,2,4,6},{0,1,2,3},{0,3,5,6}]
target=[set(range(8))-c for c in S8 if 1 in c]
assert len(target)==2 and len(target[0]&target[1])==2
for e in range(8):
    B=[b for b in expected if not b>>e&1]
    assert len(B)==2 and (B[0]&B[1]).bit_count()==2
print('Eight deletion isomorphisms to actual dual contraction verified by two-block intersection.')
