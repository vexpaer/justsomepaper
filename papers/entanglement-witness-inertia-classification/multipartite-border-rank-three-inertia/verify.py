"""Exact finite certificates for universal small rank-three witness signatures.
No floating point and no CAS. Nonzero modular minors lift to characteristic 0.
"""
from itertools import combinations
from collections import Counter
from math import prod
P=1000003
def jac_rank(v, masks, seed=42):
    x=[]; z=seed
    for _ in range(3):
        a=[]
        for j in range(v):
            z=(1664525*z+1013904223)%(2**32)
            a.append(1+z%(P-1))
        x.append(a)
    M=[]
    for m in masks:
        ids=[j for j in range(v) if m>>j&1]
        row=[]
        for a in x:
            row.append(prod(a[j] for j in ids)%P)
            row.extend(prod(a[j] for j in ids if j!=k)%P if k in ids else 0 for k in range(v))
        M.append(row)
    rank=0
    for j in range(3*(v+1)):
        i=next((i for i in range(rank,len(M)) if M[i][j]),None)
        if i is None: continue
        M[rank],M[i]=M[i],M[rank]
        a=M[rank]; u=pow(a[j],P-2,P)
        a[j:]=[q*u%P for q in a[j:]]
        for i in range(rank+1,len(M)):
            c=M[i][j]
            if c: M[i][j:]=[(b-c*t)%P for b,t in zip(M[i][j:],a[j:])]
        rank+=1
        if rank==len(M):break
    return rank
def masks(v,k):
    return [sum(1<<i for i in c) for c in combinations(range(v),k)]
def cores(v):
    # Every face of size >=4 forces >=16 faces; with <=16 it is the full 4-cube.
    E=masks(v,2); T=masks(v,3)
    base=[0]+masks(v,1)
    budget=16-len(base)
    for e in range(min(budget,len(E))+1):
        for edges in combinations(E,e):
            Eset=set(edges)
            triangles=[t for t in T if all(a in Eset for a in E if a&t==a)]
            for t in range(min(budget-e,len(triangles))+1):
                # Quick core incidence bound.
                if 2*e+3*t<3*v:continue
                for ts in combinations(triangles,t):
                    S=base+list(edges)+list(ts)
                    if all(sum(bool(m>>j&1) for m in S)>=4 for j in range(v)):
                        yield frozenset(S)
    if v==4:yield frozenset(range(16))
def rectangle(left,right):
    return frozenset(a|b for a in left for b in right)
def expected(v,S):
    if v==4 and S==frozenset(range(15)):return 14,"tetrahedron-boundary"
    if v==4 and S==frozenset(range(16)):return 14,"tetrahedron"
    if v==5:
        if S==frozenset([0]+masks(v,1)+masks(v,2)):return 15,"K5-pair"
        for i,j in combinations(range(v),2):
            left=[0,1<<i,1<<j,(1<<i)|(1<<j)]
            right=[0]+[1<<a for a in range(v) if a not in (i,j)]
            if S==rectangle(left,right):return 15,"pair-times-star"
    if v==6:
        for A in combinations(range(v),3):
            left=[0]+[1<<a for a in A];right=[0]+[1<<a for a in range(v) if a not in A]
            if S==rectangle(left,right):return 15,"star-times-star"
    return len(S),"full"
def extend(v,S):
    for m in range(1,1<<v):
        if m not in S and all((m^(1<<j)) in S for j in range(v) if m>>j&1):
            yield S|{m}
def det(a):
    n=len(a)
    if n==1:return a[0][0]
    return sum((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]]) for j in range(n))
def flatt(x,A,B):
    return [[x[a|b] for b in B] for a in A]
def elimination():
    # Two different flattening determinants linear in x_1111.
    # Their resultant is a nonzero polynomial on the other 15 coordinates.
    A=[0,1,2,3];B=[0,4,8,12];C=[0,1,4,5];D=[0,2,8,10]
    for seed in range(1,100):
        x=[(i*i+seed*i+3*i**3)%17-8 for i in range(16)]; x[15]=0
        a=det(flatt(x,A,B));b=det(flatt(x,C,D))
        x[15]=1
        c=det(flatt(x,A,B))-a;d=det(flatt(x,C,D))-b
        if a*d-b*c:
            print('nonzero elimination resultant',a*d-b*c,'point',x[:15])
            assert c or d
            return
    raise AssertionError
def qutrit_ideals():
    # Plane partitions in the 3x3x3 box, by all weakly decreasing 3-tuples.
    from itertools import product
    rows=[r for r in product(range(4),repeat=3) if r[0]>=r[1]>=r[2]]
    for a in rows:
        for b in rows:
            if any(x<y for x,y in zip(a,b)):continue
            for c in rows:
                if any(x<y for x,y in zip(b,c)):continue
                yield [sum(1<<(2*j+t-1) for j,t in enumerate((i,k,l)) if t)
                       for i,r in enumerate((a,b,c)) for k,h in enumerate(r) for l in range(h)]
def qutrit_check():
    # Every rank needed for the inertia upper bounds is certified from below.
    # No assertion of upper rank from modular computations.
    maxima={r:0 for r in range(22)}
    n=0; total=0
    for S in qutrit_ideals():
        n+=1
        if not S:continue
        d=max(jac_rank(6,S,seed) for seed in (42,127,20261231))
        for r in range(d,22):
            maxima[r]=max(maxima[r],len(S)-d)
        total+=3
    assert n==980,n
    assert all(maxima[r]==0 for r in range(18)),maxima
    assert [maxima[r] for r in (18,19,20,21)]==[1,1,1,6],maxima
    print('3x3x3 ideals',n,'modular ranks',total)
    print('qutrit negative-count upper bounds at r=18,19,20,21', [maxima[r] for r in (18,19,20,21)])
    return total
def explicit_witnesses():
    from fractions import Fraction
    a=[[1,1,0,1],[-1,-1,-1,0],[0,-1,0,1],[0,1,1,0]]
    v=[sum(prod(x[j] for j in range(4) if m>>j&1) for x in a) for m in range(16)]
    assert v==[4,0,0,2,0,1,2,-1,2,1,0,1,0,0,0,0]
    A=[0,1,2,3];B=[0,4,8,12];C=[0,1,4,5];D=[0,2,8,10]
    w=v[:15]+[0];a=det(flatt(w,A,B));b=det(flatt(w,C,D));w[15]=1
    c=det(flatt(w,A,B))-a;d=det(flatt(w,C,D))-b
    f=a*d-b*c;n=sum(z*z for z in v[:15]);assert (f,n,b)==(-32,32,-4)
    eta=Fraction(f*f,2*2016**2*n**7)
    assert 0<eta<1
    print('explicit four-qubit rank-15 witness eta',eta)
    x=[[1,-1,1,0,1,-1],[-1,0,1,-1,0,0],[0,-1,0,1,0,-1],[-1,-1,-1,0,1,-1]]
    def M(*ids):return sum(prod(a[j] for j in ids) for a in x)
    scale=M();mu=[M(j) for j in range(6)]
    def C(i,j):return [[scale*M(2*i+a,2*j+b)-mu[2*i+a]*mu[2*j+b] for b in range(2)] for a in range(2)]
    def adj(a):return [[a[1][1],-a[0][1]],[-a[1][0],a[0][0]]]
    def mm(a,b):return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    p=mm(mm(list(map(list,zip(*adj(C(0,1))))),C(1,2)),adj(C(0,2)))
    g=p[0][1]-p[1][0]
    w=[scale]+mu+[M(2*i+a,2*j+b) for i,j in ((0,1),(0,2),(1,2)) for a in range(2) for b in range(2)]
    n=sum(z*z for z in w);assert (g,n)==(64,57)
    eta=Fraction(g*g,2*384**2*n**6)
    assert 0<eta<1
    print('explicit three-qutrit rank-19 witness eta',eta)
def main():
    table=Counter(); names=Counter(); n=0; extensions=0
    for v in range(1,7):
        for S in cores(v):
            want,name=expected(v,S)
            ranks=[jac_rank(v,sorted(S),seed) for seed in (42,127,20261231)]
            assert max(ranks)==want,(v,sorted(S),ranks,want,name)
            table[v,len(S)]+=1;names[name]+=1;n+=1
            if len(S)==16 and want==15:
                for U in extend(v,S):
                    assert len(U)==17
                    assert max(jac_rank(v,sorted(U),seed) for seed in (42,127,20261231))>=16,(v,S,U)
                    extensions+=1
    assert n==735,(n,table)
    assert names==Counter({'full':712,'tetrahedron-boundary':1,'tetrahedron':1,'K5-pair':1,'pair-times-star':10,'star-times-star':10}),names
    elimination()
    print('core counts',sorted(table.items()))
    print('types',sorted(names.items()))
    print('rank-increasing one-face extensions',extensions)
    q=qutrit_check()
    explicit_witnesses()
    print('exact modular Jacobian ranks',3*(n+extensions)+q)
    print('PASS')
if __name__=='__main__':main()
