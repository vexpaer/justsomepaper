# Independent exact verification of finite witnesses; source only supplies data.
import verify as original
from itertools import combinations,permutations
from collections import Counter
import json
checks=Counter()
def cc(V,E):
    V=set(V); A={v:set() for v in V}
    for u,v in E:
        if u in A and v in A:A[u].add(v);A[v].add(u)
    out=[]
    while V:
        X={min(V)}
        while True:
            Y=X|set().union(*(A[v] for v in X))
            if X==Y:break
            X=Y
        out.append(X);V-=X
    return out
def reach(V,E,root):
    X={root}
    while True:
        Y=X|{v for u,v in E if u in X}
        if X==Y:return X
        X=Y
def pack(S,T,E,Q,J):
    V=S|T; E=set(E)
    assert set().union(*map(set,J))==E and sum(map(len,J))==len(E)
    for k,F in enumerate(J):
        O=Counter(u for u,v in F);I=Counter(v for u,v in F)
        assert all(O[s]==1+(s in Q[k]) for s in S)
        assert all(I[t]==1 for t in T)
        R=E|{(v,u) for u,v in F}; root=min(V)
        assert reach(V,R,root)==V==reach(V,{(v,u) for u,v in R},root)
        checks['packing_colors']+=1
    for k in range(3):
        assert len(Q[k])==len(T)-len(S)
    checks['packed_graphs']+=1
    if len(V) in (37,135):
        open('certificate-'+str(len(V))+'.json','w').write(json.dumps(dict(S=sorted(S),T=sorted(T),E=sorted(E),Q=list(map(sorted,Q)),J=list(map(sorted,J))),indent=2))
def planar(V,E,rot):
    E=set(E);D=E|{(v,u) for u,v in E}; successor={}
    for v,neighbors in rot.items():
        assert set(neighbors)=={u for a,u in D if a==v}
        for i,u in enumerate(neighbors):successor[u,v]=(v,neighbors[(i-1)%len(neighbors)])
    assert set(successor)==D==set(successor.values())
    F=0
    while D:
        a=min(D);b=a
        while True:
            D.remove(b);b=successor[b]
            if b==a:break
        F+=1
    assert len(V)-len(E)+F==2
    checks['rotations']+=1
    return len(V),len(E),F
def kconn(V,E,k):
    for m in range(k):
        for W in combinations(sorted(V),m):
            assert len(cc(set(V)-set(W),E))==1
            checks['vertex_deletions']+=1
    return True
def separator(S,T,E,Q,k,W):
    C=cc((S|T)-set(W),E)
    O=set().union(*[Q[j] for j in range(3) if j!=k])
    assert set(W).isdisjoint(O) and len(C)>len(W)
    assert all(len(X&O)%2==0 for X in C)
    checks['separators']+=1
    return len(W),len(C)
original.verify_3_dijoin_packing=pack
original.verify_planar_rotation_system=planar
# Original D26 also tests not 3-connected, so keep that implementation and independently check positive calls on the actual 37/135 graphs.
def k(V,E,k):
    if original_check(V,E,k):return kconn(V,E,k)
    return False
original_check=original.is_k_vertex_connected
original.is_k_vertex_connected=k
original.verify_handshaking_separator=separator
original.check_1_D26()
original.check_2_and_3_Theorem1()
original.check_4_Theorem2()
# Fixed table of U10 witnesses, copied as data from manuscript, all 6 permutations.
T=list(permutations(range(3)))
rows=[
['01 03 12 25 34','00 13 14 22 35','05 11 20 24 33'],
['01 03 12 24 35','00 11 13 25 34','05 14 22 20 33'],
['00 03 12 25 34','01 13 14 22 35','05 11 20 24 33'],
['00 01 13 24 35','03 11 12 25 34','05 14 22 20 33'],
['00 03 12 25 34','01 13 14 20 35','05 11 22 24 33'],
['00 01 13 25 34','03 12 14 20 35','05 11 22 24 33']]
S={'s'+str(i) for i in range(4)};V=S|{'t'+str(i) for i in range(6)}|{'x'}
E={('s'+a,'t'+b) for a,b in ['00','01','03','11','12','13','14','22','20','24','25','33','34','35','05']}
B={('x','t'+str(i)) for i in range(3)}
for p,row in zip(T,rows):
    J=[{('s'+a,'t'+b) for a,b in s.split()} for s in row]
    assert set.union(*J)==E and sum(map(len,J))==15, (p, E-set.union(*J), set.union(*J)-E)
    for k,F in enumerate(J):
        F=F|{('x','t'+str(p.index(k)))}
        O=Counter(u for u,v in F);I=Counter(v for u,v in F)
        assert all(O[s]==1+(s=='s'+str(k)) for s in S)
        assert all(I['t'+str(i)]==1 for i in range(6))
        R=E|B|{(v,u) for u,v in F}
        assert reach(V,R,'x')==V
        assert reach(V,{(v,u) for u,v in R},'x')==V
        checks['table_SCCs']+=1
# Adding a cubic external vertex gives a 3-connected planar gadget (rotation check in original inflation).
kconn(V,E|B,3)
print(dict(checks))
