"""Exact structural replay, Python standard library only.

All claims are proved in the manuscript. This checker supplies the finite
2x2 concept classification, parity obstruction checks and exhaustive
unrestricted four-shore profile certificate; no randomized evidence.
"""
from itertools import product
from collections import Counter
from math import prod

def concepts(p,q,H):
    # Source closure of a nonempty sink-neighborhood.
    out=set()
    for i in range(p):
        nn=sorted(j for j in range(q) if (i,j) in H)
        for m in range(1,1<<len(nn)):
            B=frozenset(nn[k] for k in range(len(nn)) if (m>>k)&1)
            A=frozenset(i for i in range(p) if all((i,j) in H for j in B))
            B=frozenset(j for j in range(q) if all((i,j) in H for i in A))
            out.add((A,B))
    return out

def common_edge_classification():
    three=four=0
    for m in range(16):
        H={(i,j) for i in range(3) for j in range(3) if i==0 or j==0}
        off={(i+1,j+1) for i,j in product(range(2),repeat=2) if m>>(2*i+j)&1}
        H|=off
        Q=[(A,B) for A,B in concepts(3,3,H) if 0 in A and 0 in B]
        if len(Q)>=3:
            if len(off)==1:
                three+=1
                Q.sort(key=lambda C:len(C[0]))
                assert [len(A) for A,B in Q]==[1,2,3]
                assert all(Q[i][0]<Q[i+1][0] and Q[i][1]>Q[i+1][1] for i in range(2))
            else:
                assert len(off)==2 and len({i for i,j in off})==len({j for i,j in off})==2
                assert len(Q)==4
                four+=1
    assert (three,four)==(4,2)
    print("16 common-edge tables: four three-member chains, two H7 diamonds; all others <=2")

H7={(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,2)}
def cut(A,B,edge):
    i,j=edge
    return i not in A and j not in B

def h7_checks():
    checks=0
    for p in range(4,12):
        for q in range(5,12):
            M=concepts(p,q,H7)
            assert len(M)==4
            c0=(frozenset([0,1]),frozenset([0,1]))
            c1=(frozenset([0,2]),frozenset([0,2]))
            E=[(3,3),(2,4),(1,4)]
            E+=[(1,2),(2,1)]*2
            E+=[(i,0) for i in range(3,p)]*2
            E+=[(0,j) for j in range(3,q) if j!=4]*2
            assert all(e not in H7 for e in E)
            assert min(sum(e[0]==i for e in E) for i in range(p))>=2
            assert min(sum(e[1]==j for e in E) for j in range(q))>=2
            F=[{k for k,e in enumerate(E) if cut(*c0,e)},
               {k for k,e in enumerate(E) if cut(*c1,e)},
               {k for k,e in enumerate(E) if e[1]==4}]
            assert F==[{0,1},{0,2},{1,2}]
            assert not any(all(len({(c>>k)&1 for k in row})==2 for row in F) for c in range(8))
            # Noncontainment of all four cuts on the actual unweighted graph.
            full={(i,j) for i in range(p) for j in range(q)}-H7
            C=[{e for e in full if cut(A,B,e)} for A,B in M]
            assert all(not (x<y) for x in C for y in C)
            checks+=1
    plateaus=0
    for p in range(5,12):
        for q in range(5,12):
            B=[(2,4),(4,2),(2,1),(1,2)]+[(i,0) for i in range(3,p)]+[(0,j) for j in range(3,q)]
            R=[(1,4),(4,1),(2,1),(1,2)]+[(i,0) for i in range(3,p)]+[(0,j) for j in range(3,q)]
            E=B+R;colors=[0]*len(B)+[1]*len(R);M=concepts(p,q,H7)
            def bad(colors):
                return [(A,B,c) for A,B in M for c in (0,1)
                       if not any(colors[k]==c and cut(A,B,e) for k,e in enumerate(E))]
            for i in range(p):
                assert {colors[k] for k,(u,v) in enumerate(E) if i==u}=={0,1}
            for j in range(q):
                assert {colors[k] for k,(u,v) in enumerate(E) if j==v}=={0,1}
            assert min(sum(cut(A,B,e) for e in E) for A,B in M)>=2
            assert len(bad(colors))==2
            tested=set()
            for A,B,missing in bad(colors):
                for k,(u,v) in enumerate(E):
                    if not cut(A,B,(u,v)):continue
                    c=colors[k]; assert c!=missing
                    assert sum(colors[i]==c and a==u for i,(a,b) in enumerate(E))>=2
                    assert sum(colors[i]==c and b==v for i,(a,b) in enumerate(E))>=2
                    cs=colors.copy();cs[k]^=1
                    assert len(bad(cs))==2
                    tested.add(k)
            assert len(tested)==4
            plateaus+=1
    print("H7 parity witnesses",checks,"plateau witnesses",plateaus,"PASS")

# A sink-closed cut on each three-edge path selects exactly one of:
# e=x->u, f=y->u, g=y->v, and the four endpoint memberships are forced.
shore={'e':(0,1,1,1),'f':(1,0,1,0),'g':(0,0,0,1)}
patterns=[[] for _ in range(4)]
for abc in product('efg',repeat=3):
    b=tuple(int(a=='f') for a in abc)
    c=tuple(x^b[0] for x in b)
    patterns[c[1]*2+c[2]].append(abc)

def profiles(P):
    S=[0]*6;T=[0]*6
    for bit,pat in enumerate(P):
        for i,a in enumerate(pat):
            x,y,u,v=shore[a]
            S[i]|=x<<bit;S[i+3]|=y<<bit;T[i]|=u<<bit;T[i+3]|=v<<bit
    return tuple(S),tuple(T)

F={(i,i) for i in range(3)}|{(i+3,i) for i in range(3)}|{(i+3,i+3) for i in range(3)}
def core(S,T):
    H={(i,j) for i,a in enumerate(S) for j,b in enumerate(T) if a&~b}
    W={(i,j) for i,a in enumerate(S) for j,b in enumerate(T)
       if a==b and i not in (3,4,5) and j not in (0,1,2) and (i,j) not in F}
    assert not F&H
    ds=tuple(sum(i==a for a,b in H) for i in range(len(S)))
    dt=tuple(sum(j==b for a,b in H) for j in range(len(T)))
    return H,W,ds,dt

def explicit_cut(S,T,H,W,sm,tm):
    # Nonempty proper sink-closed set; incoming weighted cut.
    p=len(S);q=len(T)
    if not sm and not tm or sm==(1<<p)-1 and tm==(1<<q)-1:return None
    if any(sm>>i&1 and not(tm>>j&1) and (i,j) not in H for i in range(p) for j in range(q)):return None
    return sum((1 if (i,j) in F else 2) for i,j in F|W if not(sm>>i&1) and tm>>j&1)

def degrees_and_necessity(S,T,H,W):
    p=len(S);q=len(T)
    # For fixed nonempty proper source set, the minimum is at its full
    # allowed sink neighborhood. Empty source set needs a singleton sink.
    N=[sum(1<<j for j in range(q) if (i,j) not in H) for i in range(p)]
    m0=min(sum((1 if (i,j) in F else 2) for i,jj in F|W if jj==j) for j in range(q))
    if m0<2:return False
    # No isolated allowed sinks under m0>=2, so all sources forces entire shore.
    for sm in range(1,(1<<p)-1):
        tm=0
        for i in range(p):
            if sm>>i&1:tm|=N[i]
        c=explicit_cut(S,T,H,W,sm,tm)
        assert c is not None
        if c<2:return False
    return True

def parity_profile_certificate():
    assert [len(x) for x in patterns]==[9,6,6,6]
    hist=Counter();valid=Counter();low=[];survivors=[];seen=set()
    for P in product(*patterns):
        S,T=profiles(P);assert (S,T) not in seen;seen.add((S,T))
        assert len(set(S[:3]))==len(set(T[3:]))==3 and not(set(S[:3])&set(T[3:]))
        # One auxiliary of every missing profile on each side is compulsory.
        S+=tuple(sorted(set(T[3:])));T+=tuple(sorted(set(S[:3])))
        H,W,ds,dt=core(S,T);d=max(ds+dt);hist[d]+=1
        if degrees_and_necessity(S,T,H,W):
            valid[d]+=1;survivors.append((S,T,H,W))
        if d!=6:continue
        extS=[a for a in range(16) if all(not a&~b for j,b in enumerate(T) if dt[j]==6)
              and sum(bool(a&~b) for b in T)<=6]
        extT=[b for b in range(16) if all(not a&~b for i,a in enumerate(S) if ds[i]==6)
              and sum(bool(a&~b) for a in S)<=6]
        assert extS==[0] and extT==[15]
        # Find deficient sink-closed cut extending to ANY number of extra
        # profile-0 sources (outside) and extra profile-15 sinks (inside).
        forceS=sum(1<<i for i,a in enumerate(S) if a==15)
        forceTout=sum(1<<j for j,b in enumerate(T) if b==0)
        N=[sum(1<<j for j in range(9) if (i,j) not in H) for i in range(9)]
        hit=None
        for sm in range(1,511):
            if sm&forceS!=forceS:continue
            tm=0
            for i in range(9):
                if sm>>i&1:tm|=N[i]
            if tm&forceTout:continue
            c=explicit_cut(S,T,H,W,sm,tm)
            if c is not None and c<2:hit=(sm,tm,c);break
        assert hit and hit[2]==1
        low.append((P,hit))
    assert hist==Counter({6:6,7:412,8:1526}) and valid==Counter({7:2})
    print("1,944 normalized profiles; forced-core delta histogram",dict(sorted(hist.items())))
    print("9x9 maximal safe cores of minimum cut >=2",dict(valid))
    for P,hit in low: print("delta6 arbitrary-size obstruction","/".join("".join(x) for x in P),hit)
    # Independent exhaustive full-shore verification and parity check for both
    # admissible degree-7 constructions.
    for S,T,H,W in survivors:
        assert len(H)==51 and len(W)==6
        wcounts=Counter()
        for sm,tm in product(range(512),repeat=2):
            c=explicit_cut(S,T,H,W,sm,tm)
            if c is not None:wcounts[c]+=1
        assert min(wcounts)==2
        fs=sorted(F)
        star=[{k for k,(u,v) in enumerate(fs) if u==i+3} for i in range(3)]
        star+=[{k for k,(u,v) in enumerate(fs) if v==i} for i in range(3)]
        four=[{k for k,(u,v) in enumerate(fs) if not(S[u]>>j&1) and T[v]>>j&1} for j in range(4)]
        assert sorted(map(len,star+four))==[2]*6+[3]*4
        assert not any(all(len({mask>>k&1 for k in row})==2 for row in star+four) for mask in range(512))
        print("Degree-7 witness",S,T,"all 262144 shores checked, 512 F-colorings impossible")
    print("Arbitrary-size degree-six impossible in the specified architecture PASS")

if __name__=='__main__':
    common_edge_classification()
    h7_checks()
    parity_profile_certificate()
    print("ALL CHECKS PASSED")
