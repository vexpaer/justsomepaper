from itertools import product, combinations
from math import prod
from random import Random
from collections import Counter, defaultdict
from fractions import Fraction as Q

def words(parts,clones=False):
    axes = [tuple(a for a,k in enumerate(w) for _ in range(k if clones else 1)) for w in parts]
    return list(product(*axes))

def adj(words):
    return [sum(1<<j for j,y in enumerate(words) if all(a!=b for a,b in zip(x,y))) for x in words]

def bits(S):
    while S:
        l=S&-S; S-=l
        yield l.bit_length()-1

def check_set(S, adj, N=None):
    L=[]; U=[]; P=[]
    for i in bits(S):
        if not adj[i]&S: L.append(i); continue
        p=next((j for j in bits(adj[i]&~S) if adj[j]&S==1<<i),None)
        if p is None: return None
        U.append(i); P.append(p)
    return L,U,P

def compress(F,d):
    for _ in range(10000):
        old=F
        for i in range(d):
            counts=Counter(x[:i]+x[i+1:] for x in F)
            F={x[:i]+(j,)+x[i:] for x,k in counts.items() for j in range(k)}
        if F==old:return F
    raise AssertionError('compression must terminate')

def complete(D,d,big=False):
    D=set(D); full=(1<<d)-1
    assert all((full^a) not in D for a in D)
    if big:
        missing={a for a in range(full+1) if a not in D and (full^a) not in D}
        A=max(missing,key=int.bit_count)
        assert A.bit_count()>=2
        D.update(b for b in range(full+1) if b&A==b)
    for a in sorted(range(full+1),key=int.bit_count):
        if a not in D and (full^a) not in D: D.add(a)
    assert len(D)==1<<(d-1)
    assert all((a|b)!=full for a in D for b in D)
    assert all(a^(1<<i) in D for a in D for i in bits(a))
    return D

def w(mask,parts):
    return prod(sum(a[1:]) if mask>>i&1 else a[0] for i,a in enumerate(parts))

def formula(parts):
    N=prod(map(sum,parts)); p=[Q(max(a),sum(a)) for a in parts]; H=[a for a in p if a>=Q(1,2)]
    if not H:return int(N*max(p))
    h=[prod(a if bit else 1-a for a,bit in zip(H,mask)) for mask in product((0,1),repeat=len(H))]
    out=N*sum(max(a,b) for a,b in zip(h,h[::-1]))/2
    assert out.denominator==1
    return int(out)

def span_rank(F,d,P=1009):
    basis={}
    for x in F:
        a=[prod(x[i] for i in bits(m))%P for m in range(1<<d)]
        for j in sorted(basis):
            c=a[j]
            if c: a=[(v-c*w)%P for v,w in zip(a,basis[j])]
        k=next((j for j,v in enumerate(a) if v),None)
        if k is not None:
            c=pow(a[k],-1,P); basis[k]=[v*c%P for v in a]
    return len(basis)

def constructive(vertices, S, parts, LUP, check_rank=True):
    L,U,P=LUP; d=len(parts)
    F={vertices[i] for i in L}
    Fc=compress(F,d)
    D={sum(1<<i for i,a in enumerate(x) if a) for x in Fc}
    if check_rank:
        r=span_rank(F,d); rc=span_rank(Fc,d)
        assert len(D)==rc<=r and len(U)+2*r<=1<<d
        for i,p in zip(U,P):
            assert all(a!=b for a,b in zip(vertices[i],vertices[p]))
    if not L:
        maxslab=max(a[0]*prod(sum(b) for j,b in enumerate(parts) if j!=i) for i,a in enumerate(parts))
        assert maxslab>=S.bit_count()
        if d>=3 and U: assert maxslab>S.bit_count()
        return
    D2=complete(D,d,big=bool(U) and d>=3)
    val=sum(w(a,parts) for a in D2)
    assert val>=S.bit_count()
    if d>=3 and U: assert val>=S.bit_count()+2

small=[
 ((1,1,1),(1,1,1)),
 ((1,1,1),(1,1,1,1)),
 ((1,1,1,1),(1,1,1,1)),
 ((2,1,1),(1,1,1)),
 ((2,1,1),(2,1,1)),
 ((3,1,1),(1,1,1)),
 ((2,1),(3,1)),
 ((2,1),(2,1,1)),
 ((1,1),(1,1),(1,1,1)),
]
for parts in small:
    V=words(parts,True); E=adj(V); N=len(V)
    maximum_alpha=maximum_ir=0; nonindmax=0; feasible=0
    for S in range(1<<N):
        k=S.bit_count()
        if not any(E[i]&S for i in bits(S)):
            maximum_alpha=max(k,maximum_alpha)
        test=check_set(S,E)
        if test is not None:
            feasible+=1; maximum_ir=max(k,maximum_ir)
            if test[1]:nonindmax=max(k,nonindmax)
            if all(len(a)>=3 for a in parts) and k<5:
                constructive(V,S,parts,test)
    assert maximum_alpha==maximum_ir==formula(parts)
    print("exhaustive",parts,N,"alpha=IR",maximum_alpha,"largest non-independent",nonindmax,"irredundant",feasible)

rng=Random(20261208)
num_social=0; num_mixed=0; profiles=0
for trial in range(32):
    d=3+trial%2
    parts=tuple((rng.randint(1,3),1,1) for _ in range(d))
    V=words(parts,True); E=adj(V); N=len(V)
    for samp in range(50):
        i=rng.randrange(N); j=rng.choice(list(bits(E[i]))); S=(1<<i)|(1<<j)
        if check_set(S,E) is None: continue
        for _ in range(16):
            a=rng.randrange(N); cand=S|(1<<a)
            if check_set(cand,E) is not None:S=cand
        T=check_set(S,E); assert T is not None
        constructive(V,S,parts,T)
        num_social+=bool(T[1]); num_mixed+=bool(T[0] and T[1])
assert num_mixed>0
print("random verified social and mixed:",num_social,num_mixed)
# Exact Boolean independence and profile comparisons via enumeration of all downsets.
for d in (2,3,4):
    D=[]
    for F in range(1<<(1<<d)):
        A=set(bits(F)); full=(1<<d)-1
        if all((a^(1<<j)) in A for a in A for j in bits(a)):D.append(A)
    for _ in range(80):
        parts=tuple(tuple(sorted([rng.randint(1,9),1,1],reverse=True)) for _ in range(d))
        N=prod(map(sum,parts)); weights=[w(a,parts) for a in range(1<<d)]; full=(1<<d)-1
        exact=max(sum(weights[a] for a in A) for A in D if all(a^full not in A for a in A))
        assert exact==formula(parts)
        if all(a[0]*2>=sum(a) for a in parts):
            order=sorted(range(1<<d),key=lambda a:(-weights[a],a.bit_count()))
            check=[(sum(weights[a] for a in A),sum(weights[a^full] for a in A)) for A in D]
            prefix=[(sum(weights[a] for a in order[:r]),sum(weights[a^full] for a in order[:r])) for r in range(len(order)+1)]
            for m in {0,1,N//2,N-1,N}|{x for x,y in check}:
                assert min(y for x,y in check if x>=m)==next(y for x,y in prefix if x>=m); profiles+=1
print("Boolean verification: 240 weighted independence cases;",profiles,"profile thresholds")
