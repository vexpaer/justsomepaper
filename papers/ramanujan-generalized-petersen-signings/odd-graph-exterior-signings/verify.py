"""Exact verifier. No numerical optimization, external graph data or third-party dependencies."""
import itertools as it
import math,json,hashlib
from pathlib import Path

def sets(n,k):return list(it.combinations(range(n),k))
def sign(xs):
    return (-1)**sum(a>b for i,a in enumerate(xs) for b in xs[i+1:])
def complement(xs,n):return tuple(i for i in range(n) if i not in xs)
def dot(A,B):
    C=[]
    for row in A:
        acc={}
        for j,a in row.items():
            for k,b in B[j].items():acc[k]=acc.get(k,0)+a*b
        C.append({k:a for k,a in acc.items() if a})
    return C
def trans(A,n):
    C=[{} for _ in range(n)]
    for i,row in enumerate(A):
        for j,a in row.items():C[j][i]=a
    return C
def sc(A,c):return [{j:a*c for j,a in r.items()} for r in A]
def even(k):
    n=2*k+1; V=sets(n,k); idx={a:i for i,a in enumerate(V)}
    A=[{} for _ in V]
    for i,S in enumerate(V):
        U=complement(S,n)
        for t in U:
            T=tuple(x for x in U if x!=t)
            A[i][idx[T]]=sign(S+T+(t,))
    assert A==trans(A,len(A))
    assert all(len(r)==k+1 for r in A)
    assert dot(dot(A,A),A)==sc(A,n)
    n0=len(A);assert sum(len(r) for r in dot(A,A))==n0*(1+k*(k+1))
    return n0
def odd(k):
    n=2*k;V=sets(n,k);W=sets(n,k-1);idx={a:i for i,a in enumerate(V)}
    D=[]; B=[{} for _ in V]
    for S in V:
        T=complement(S,n);D.append({idx[T]:sign(S+T)*(-1 if 0 in S else 1)})
    assert D==trans(D,len(V))
    assert dot(D,D)==[{i:1} for i in range(len(V))]
    for j,T in enumerate(W):
        for t in complement(T,n):
            U=tuple(sorted((t,)+T));S=complement(U,n)
            B[idx[S]][j]=sign((t,)+T)*sign(U+S)
    Bt=trans(B,len(W));G=dot(B,Bt);assert dot(G,G)==sc(G,2*k)
    U=dot(dot(G,D),G);assert any(U)
    assert dot(dot(U,U),U)==sc(U,16*k*k*(2*k-1))
    A=[dict(D[i],**{}) for i in range(len(V))]+[{} for _ in W]
    # Verify actual graph support under labels V, {n}+W.
    labels=V+[T+(n,) for T in W]
    for i,row in enumerate(B):
        for j,s in row.items():A[i][len(V)+j]=s;A[len(V)+j][i]=s
    assert A==trans(A,len(A))
    assert all(len(row)==k+1 and all(set(labels[i]).isdisjoint(labels[j]) for j in row) for i,row in enumerate(A))
    return len(A),sum(len(r) for r in U)

def hexagon_proof_checks(k):
    n=2*k+1;V=sets(n,k);idx={a:i for i,a in enumerate(V)}
    edges={};pairs=0;negative=0
    # canonical lifted sign under complement labeling, check every star triangle
    for i,S in enumerate(V):
        U=complement(S,n)
        for t in U:
            T=tuple(x for x in U if x!=t)
            j=idx[T];a=sign(S+T+(t,))
            if (j,i) in edges:assert edges[j,i]==(-1)**k*a
            edges[i,j]=a
    for R in sets(n,k-1):
        for x,y,z in it.combinations(complement(R,n),3):
            X=tuple(sorted(R+(x,)));Y=tuple(sorted(R+(y,)));Z=tuple(sorted(R+(z,)))
            Txy=complement(R+(x,y),n);Tyz=complement(R+(y,z),n);Tzx=complement(R+(z,x),n)
            cyc=[(X,Txy),(Y,Txy),(Y,Tyz),(Z,Tyz),(Z,Tzx),(X,Tzx)]
            assert math.prod(edges[idx[a],idx[b]] for a,b in cyc)==-1
            negative+=1
    # All Johnson triangles are either star-type above or 3 sets in one (k+1)-set.
    # Independent connectivity/bipartition check of odd graph.
    adj=[[] for _ in V]
    for i,j in edges:adj[i].append(j)
    col={0:0};stack=[0];oddcycle=False
    while stack:
        i=stack.pop()
        for j in adj[i]:
            if j not in col:col[j]=1-col[i];stack.append(j)
            elif col[j]==col[i]:oddcycle=True
    assert len(col)==len(V) and oddcycle
    return negative

# Pure-python graph builders. Same specified ordering as R15.
def adjacency(labels,edge):
    return [[int(i!=j and edge(a,b)) for j,b in enumerate(labels)] for i,a in enumerate(labels)]
def kn(n,k):return adjacency(sets(n,k),lambda a,b:set(a).isdisjoint(b))
def clebsch():return adjacency(range(16),lambda a,b:(a^b).bit_count() in (1,4))
def shrik():
    return adjacency([divmod(i,4) for i in range(16)],lambda a,b:((a[0]-b[0])%4,(a[1]-b[1])%4) in {(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)})
def schlafli():
    vertices=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]+[('c',i,j) for i,j in it.combinations(range(6),2)]
    def edge(a,b):
        if a[0]==b[0]=='c':return not set(a[1:]).isdisjoint(b[1:])
        if a[0]=='c' or b[0]=='c':
            if a[0]=='c':a,b=b,a
            return a[1] not in b[1:]
        return a[0]==b[0] or a[1]==b[1]
    return adjacency(vertices,edge)
def hs():
    vertices=[(0,h,j) for h in range(5) for j in range(5)]+[(1,i,k) for i in range(5) for k in range(5)]
    def edge(a,b):
        if a[0]==b[0]:return a[1]==b[1] and (a[2]-b[2])%5 in ((1,4) if a[0]==0 else (2,3))
        if a[0]==1:a,b=b,a
        return b[2]==(a[2]-a[1]*b[1])%5
    return adjacency(vertices,edge)
def witt():
    # independent binary row words; generator [I | P]
    P=[sum(1<<j for j in range(1,12))]
    residues={1,3,4,5,9}
    for i in range(11):P.append(1+sum(1<<(j+1) for j in range(11) if i==j or (j-i)%11 not in residues))
    octads=[];hexads=[]
    for mask in range(4096):
        x=0
        for i in range(12):
            if mask>>i&1:x^=P[i]
        c=mask+(x<<12)
        if c.bit_count()==8:
            octads.append(c)
            if c&3==3:hexads.append(c>>2)
    assert len(octads)==759 and len(hexads)==77
    assert len(set(hexads))==77 and all(h.bit_count()==6 for h in hexads)
    triples={t:0 for t in sets(22,3)}
    for h in hexads:
        for t in it.combinations([j for j in range(22) if h>>j&1],3):triples[t]+=1
    assert set(triples.values())=={1}
    vertices=[(-1,0)]+[(0,i) for i in range(22)]+[(1,h) for h in hexads]
    def e(a,b):
        if a[0]>b[0]:a,b=b,a
        if a[0]==-1:return b[0]==0
        if a[0]==b[0]==1:return not (a[1]&b[1])
        if a[0]==0 and b[0]==1:return bool(b[1]>>a[1]&1)
        return False
    H=adjacency(vertices,e)
    inds=[i for i,(t,h) in enumerate(vertices) if t==1]
    m=[[H[i][j] for j in inds] for i in inds]
    inds=[i for i in inds if not (vertices[i][1]&1)]
    g=[[H[i][j] for j in inds] for i in inds]
    return H,m,g

def pd(M):
    # Bareiss elimination with exact integer division and Sylvester criterion.
    A=[r[:] for r in M];n=len(A);prev=1
    for k in range(n):
        p=A[k][k]
        if p<=0:return False
        for i in range(k+1,n):
            for j in range(i,n):
                a=p*A[i][j]-A[i][k]*A[j][k]
                b,r=divmod(a,prev);assert not r
                A[i][j]=A[j][i]=b
        prev=p
    return True

def finite():
    H,M,G=witt()
    items=[('Clebsch',clebsch(),(16,5,0,2)),('Shrikhande',shrik(),(16,6,2,2)),
       ('K(6,2)',kn(6,2),(15,6,1,3)),('K(7,2)',kn(7,2),(21,10,3,6)),('K(8,2)',kn(8,2),(28,15,6,10)),
       ('Schlafli',schlafli(),(27,16,10,8)),('Hoffman-Singleton',hs(),(50,7,0,1)),
       ('Gewirtz',G,(56,10,0,2)),('M22',M,(77,16,0,4)),('Higman-Sims',H,(100,22,0,6))]
    records=json.loads((Path(__file__).parent/'signings.json').read_text())
    assert len(records)==len(items)
    for (name,A,(n,d,l,m)),rec in zip(items, records):
        assert len(A)==n==rec['n'] and all(sum(r)==d for r in A)
        assert all(A[i][i]==0 and A[i][j]==A[j][i] in (0,1) for i in range(n) for j in range(n))
        for i in range(n):
            for j in range(n):
                assert sum(a*b for a,b in zip(A[i],A[j]))==(d if i==j else l if A[i][j] else m)
        # Nontrivial eigenvalues satisfy x²-(l-m)x-(d-m)=0.
        # Certify interval [-2sqrt(d−1), +2sqrt(d−1)] by a smaller integer bound.
        b=math.isqrt(4*(d-1));assert b<d
        assert 2*b>=abs(l-m) and b*b-abs(l-m)*b-(d-m)>=0
        # mu>0 gives connectedness, and nontrivial eigenvalues have modulus<d.
        assert m>0
        p,q=rec['p'],rec['q'];assert p*p<4*(d-1)*q*q
        S=[[0]*n for _ in range(n)];bits=iter(rec['signs'])
        for i in range(n):
            for j in range(i+1,n):
                if A[i][j]:
                    t=next(bits);assert t in '01';S[i][j]=S[j][i]=1 if t=='1' else -1
        assert next(bits,None) is None and pd([[p*int(i==j)-q*S[i][j] for j in range(n)] for i in range(n)])
        assert pd([[p*int(i==j)+q*S[i][j] for j in range(n)] for i in range(n)])
        print(f"{name} n={n} d={d}: exact SRG, strict two-sided {p}/{q} PASS")
    print("10 fixed signings, 20 exact integer PD certificates PASS")

if __name__=='__main__':
    for k in (2,4,6):print("Even k",k,even(k),"signed cubic identity PASS")
    for k in (1,3,5):print("Odd k",k,odd(k),"matching/compression polynomial PASS")
    for k in (1,2,3,4,5):print("Lift k",k,"negative hexagons",hexagon_proof_checks(k),"PASS")
    finite()
    print("ALL CHECKS PASS")
