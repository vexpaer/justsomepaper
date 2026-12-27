"""Independent min-cut oracle for complete/fan-spined oriented tree blocks."""
import random
rng=random.Random(190751)
def oracle(n,arcs):
    best=None
    for mask in range(1,(1<<n)-1):
        w=0
        for a,b,c in arcs:
            x=(mask>>a)&1;y=(mask>>b)&1
            if y and not x:break
            if x and not y:w+=c
        else:
            best=w if best is None else min(best,w)
    return best
def case(tree=True):
    N=rng.randrange(2,5) if tree else 2
    nextid=0; arcs=[]; loc=[]
    def layer(n):
        nonlocal nextid
        a=list(range(nextid,nextid+n));nextid+=n;return a
    X=[layer(rng.randrange(1,3))for _ in range(N)]
    def fan(A,B):
        e=[(u,v,rng.randrange(5)) for u in A for v in B];arcs.extend(e);return e
    def weight(e):return sum(z[2] for z in e)
    def star(v,e):return sum(c for a,b,c in e if v in (a,b))
    def mt(A,B,r):
        ts=[1]*r;ss=[1]*r
        for j in range(r):
            if j and rng.randrange(2) and ss[j-1]==1:ts[j]=2
            if j<r-1 and ts[j]==1 and rng.randrange(2):ss[j]=2
        T=[layer(t) for t in ts];S=[layer(s) for s in ss]
        F=[fan(A,T[0])]+[fan(S[j],T[j+1]) for j in range(r-1)]+[fan(S[-1],B)]
        V=[fan(S[j],T[j]) for j in range(r)]
        m=min(map(weight,F));n=min(map(weight,V));loc.append(m+n)
        for j in range(r):
            if ts[j]>1:loc.extend(star(v,F[j]+V[j])for v in T[j])
            if ss[j]>1:loc.extend(star(v,F[j+1]+V[j])for v in S[j])
        return m,n
    if not tree:
        m=n=0
        for _ in range(rng.randrange(1,4)):
            a,b=mt(X[0],X[1],rng.randrange(1,4));m+=a;n+=b
        loc.extend([m,n]);loc.extend(star(v,arcs)for v in X[0]+X[1])
    else:
        indeg=[0]*N;outdeg=[0]*N
        for j in range(1,N):
            i=rng.randrange(j);a,b=(i,j)if rng.randrange(2)else(j,i);outdeg[a]+=1;indeg[b]+=1
            A,B=X[a],X[b];m=0
            if rng.randrange(2):m+=weight(fan(A,B))
            else:
                P=layer(1);m+=min(weight(fan(A,P)),weight(fan(P,B)))
            mode=rng.randrange(3)
            if mode==1:
                T=layer(rng.randrange(1,3));S=layer(rng.randrange(1,3))
                F=fan(A,T);V=fan(S,T);G=fan(S,B);m+=min(weight(F),weight(G))
                loc.extend(star(v,F+V) for v in T);loc.extend(star(v,V+G) for v in S)
            if mode==2:m+=mt(A,B,rng.randrange(1,3))[0]
            loc.append(m)
        for i,L in enumerate(X):
            if indeg[i] and outdeg[i]:loc.append(sum(min(sum(c for a,b,c in arcs if b==v),sum(c for a,b,c in arcs if a==v)) for v in L))
            else:loc.extend(star(v,arcs)for v in L)
    if nextid>17:return False,0
    expected=min(loc); actual=oracle(nextid,arcs)
    assert actual==expected,(tree,nextid,expected,actual,arcs)
    return True,(1<<nextid)-2
for tree in (False,True):
    ok=total=0
    while ok<350:
        made,n=case(tree);ok+=made;total+=n
    print("tree" if tree else "spineless",ok,"weighted cut cases",total,"shore masks PASS")
