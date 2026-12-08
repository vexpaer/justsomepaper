from fractions import Fraction as Q
from itertools import product
from random import Random
from math import log, tanh, prod

rng=Random(202612081008)
def measure_bits(v,p):
    return prod(q if x else 1-q for x,q in zip(v,p))
def interval_overlap(x,y,a,b):
    return max(Q(0),min(y,b)-max(x,a))

count=0
for _ in range(160):
    n=rng.randrange(3,10)
    while True:
        h=[rng.randrange(1,40) for _ in range(n)]
        w=[Q(x,sum(h)) for x in h]
        p=max(w)
        if p<Q(1,2):break
    c=1-2*p
    residual=[x*(1-c*(1-x)) for x in w]
    R=sum(residual)
    bounds=[Q(0)]
    for e in residual: bounds.append(bounds[-1]+e)
    K=[[Q(0) for _ in w] for _ in w]
    for a,b in product(range(n),repeat=2):
        if a!=b:
            z=sum(interval_overlap(bounds[a],bounds[a+1],
                                   bounds[b]+R/2+t*R,bounds[b+1]+R/2+t*R)
                  for t in (-1,0))
            K[a][b]=c*w[a]*w[b]+z
    for a,b in product(range(n),repeat=2):
        assert K[a][b]==K[b][a]
        if a==b:assert K[a][b]==0
        assert sum(K[a])==w[a]
        assert sum(K[a][j]/w[a]*K[j][b]/w[j] for j in range(n))>=c**3*w[b]
    count+=1
print(count,"exact weighted reversible couplings, two-step minorizations, and forbidden diagonals")

def complement_adj(n,k):
    words=list(product(range(k),repeat=n))
    # Nonadjacency graph: cliques are direct-product independent sets.
    adj=[sum((1<<j) for j,y in enumerate(words) if i!=j and
             any(a==b for a,b in zip(x,y))) for i,x in enumerate(words)]
    return words,adj
def cliques(P,X,A,out,adj):
    if not(P or X):
        out.append(A)
        return
    zs=P|X
    u=max((i for i in range(len(adj)) if zs>>i&1),key=lambda i:(P&adj[i]).bit_count())
    choices=P&~adj[u]
    while choices:
        b=choices&-choices; choices^=b
        v=b.bit_length()-1
        cliques(P&adj[v],X&adj[v],A|b,out,adj)
        P^=b; X|=b
word,adj=complement_adj(3,3)
sets=[]
cliques((1<<len(word))-1,0,0,sets,adj)
cases=[
    [(4,3,3),(3,3,3),(6,4,4)],       # all light
    [(3,3,3),(4,4,3),(5,5,3)],       # tied largest light parts
    [(6,2,2),(6,3,1),(9,3,1)],       # heavy complementary tie
    [(5,3,2),(6,2,2),(4,3,3)],       # one neutral, one strict, one light
    [(5,3,2),(5,4,1),(4,3,3)],       # neutral largest unique
    [(5,3,2),(5,4,1),(5,3,2)],       # all neutral
    [(9,3,2),(8,4,3),(7,4,2)],       # generic all dominant
]
num=0; unequal=0; all_tie=0
for parts in cases:
    ws=[[Q(a,sum(t)) for a in t] for t in parts]
    p=[z[0] for z in ws]
    H=[i for i,q in enumerate(p) if q>=Q(1,2)]
    coeff=[prod(ws[i][a] for i,a in enumerate(x)) for x in word]
    masses=[sum(coeff[i] for i in range(len(word)) if S>>i&1) for S in sets]
    best=max(masses)
    if H:
        bits=list(product((0,1),repeat=len(H)))
        comp=lambda x:tuple(1-y for y in x)
        a={x:measure_bits(x,[p[i] for i in H]) for x in bits}
        pred=sum(max(a[x],a[comp(x)]) for x in bits)/2
        assert pred==best
        for S,mu in zip(sets,masses):
            if mu==best:
                have={}
                for j,w in enumerate(word):
                    h=tuple(int(w[i]==0) for i in H)
                    s=S>>j&1
                    if h in have:assert have[h]==s
                    have[h]=s
                for x in bits:
                    assert have[x]+have[comp(x)]==1
                    if a[x]>a[comp(x)]:assert have[x]
                num+=1
        unequal+=len({x for x in bits if a[x]>a[comp(x)]})
        all_tie+=int(all(a[x]==a[comp(x)] for x in bits))
    else:
        assert best==max(p)
        for S,mu in zip(sets,masses):
            if mu==best:
                assert any(S==sum(1<<j for j,w in enumerate(word) if w[i]==a)
                           for i in range(3) for a in range(3))
                num+=1
print(len(sets),"maximal independent word sets enumerated;",len(cases),
      "weight profiles;",num,"optimal structures, including",all_tie,"pure tie regimes")

# Pivotal interpolation check for increasing Boolean threshold slices.
count=0
for d in range(1,9):
    cube=list(product((0,1),repeat=d))
    for _ in range(25):
        p=[Q(rng.randrange(1,45),100) for i in range(d)]
        gamma=min(Q(1,2)-u for u in p)
        w=[rng.randrange(1,9) for i in range(d)]
        bar=rng.randrange(1,sum(w)+2)
        family=[x for x in cube if sum(u*v for u,v in zip(w,x))>=bar]
        theta=Q(len(family),1<<d)
        u=sum((measure_bits(x,p) for x in family),Q(0))
        assert float(theta-u)+1e-13>=tanh(2*float(gamma))*float(min(theta,1-theta))
        count+=1
print(count,"independent heterogeneous light-bias interpolation checks")

for d in range(3,50):
    s=(d+1)//2
    for U in range(1,min(2**d,10000)+1):
        bound=max(2**s-2,U-2*d+2**s-4)
        assert U<=5*bound
        if d>=9:assert U<=bound
    assert 2**d<=8*(3**(d-1)-2**d)
print("Rank-slack constant and pure-social comparisons checked through dimension 49")

for p in [Q(1,5),Q(1,3),Q(2,5),Q(7,16)]:
    R=log(float(p))/log(float(1-p))
    for k in [5,10,25,200]:
        delta=p*(1-p)**k-(1-p)*p**k
        t=(1-p)*p**k
        ratio=float(t)/float(delta/p)**R
        assert ratio>=float(1-p)-1e-10
    assert abs(ratio-float(1-p))<1e-8
for e in [Q(1,1000),Q(1,10000),Q(1,100000)]:
    p=(Q(3,5),Q(3,5),Q(9,13)+e)
    A=measure_bits((0,0,1),p); B=measure_bits((1,1,0),p)
    assert A-B==Q(13,25)*e and A+B>Q(1,5)
print("Sharp exterior perturbation examples and positive-distance near-tie obstruction verified")

parts=[(1,1),(1,1),(6,2,2),(4,3,3)]
word=list(product(*(range(len(a)) for a in parts)))
adj=[sum((1<<j) for j,y in enumerate(word) if i!=j and
         any(a==b for a,b in zip(x,y))) for i,x in enumerate(word)]
sets=[]
cliques((1<<len(word))-1,0,0,sets,adj)
weights=[[Q(x,sum(a)) for x in a] for a in parts]
mass=[prod(weights[i][a] for i,a in enumerate(x)) for x in word]
vals=[sum(mass[j] for j in range(len(word)) if S>>j&1) for S in sets]
assert max(vals)==Q(3,5)
cut=sum(1<<j for j,w in enumerate(word) if w[2]==0)
assert all(S==cut for S,x in zip(sets,vals) if x==max(vals))
parts[-2]=(5,3,2)
weights=[[Q(x,sum(a)) for x in a] for a in parts]
mass=[prod(weights[i][a] for i,a in enumerate(x)) for x in word]
vals=[sum(mass[j] for j in range(len(word)) if S>>j&1) for S in sets]
assert max(vals)==Q(1,2)
for S,x in zip(sets,vals):
    if x!=max(vals):continue
    chart={}
    for i,w in enumerate(word):
        s=w[:2];h=int(w[2]==0);v=S>>i&1
        if (s,h) in chart:assert chart[s,h]==v
        chart[s,h]=v
    for s,h in chart:
        assert chart[s,h]+chart[tuple(1-z for z in s),1-h]==1
        assert chart[s,0]<=chart[s,1]
print(len(sets),"maximal sets checked with two balanced bipartite factors and cross-dual extremizers")
