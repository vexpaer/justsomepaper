"""Independent integer certificate and whole-turn minimax; no imported source verifier."""
from functools import cache
from itertools import combinations, product

@cache
def value(B,d):
    if not B:return -d
    if sum(B)<d:return sum(B)-d
    opts=[]
    # A subset is a legal whole turn iff its total reaches deficit and removing
    # its largest member makes total strictly below the deficit, or the turn
    # starts tied and contains exactly one member.
    for k in range(1,len(B)+1):
        for C in combinations(B,k):
            s=sum(C)
            if (d==0 and k==1) or (d>0 and s>=d and s-max(C)<d):
                R=tuple(v for v in B if v not in C)
                opts.append(-value(R,s-d))
    return max(opts)

stats=[0]*4
def check_construct(N,r):
    K=(N-4)//4
    T=N*(N+1)//2
    if r<=1:B=()
    elif r<=N:B=(1,)
    elif r<=2*N-2:B=(r-N+1,)
    else:
        m=next(m for m in range(1,K+1) if 6*m*m<=r<=2*m*(N-m)+1)
        dp=m+(r%2)
        S=(r-m-dp)//2
        delta=S-(3*m*m-m)
        q,s=divmod(delta,m)
        a=[2*m+2*i+q+(i>=m-s) for i in range(m)]
        B=tuple(x for t in a for x in (t,t+1))
        assert len(B)==len(set(B))==2*m
        assert min(B)>=2*m and max(B)<N
        assert m<=dp<=min(B)-m+1
    assert 0<=r-sum(B)<N and N not in B
    if len(B)<=1:assert r-sum(B)>=sum(B)
    return B

for N in range(8,10001):
    K=(N-4)//4
    hi=2*N-2
    for m in range(1,K+1):
        lo=6*m*m; h=2*m*(N-m)+1
        assert lo<=hi+1 and h>=lo
        hi=max(hi,h)
        stats[0]+=1
    assert hi==2*K*(N-K)+1
for N in range(8,121):
    K=(N-4)//4
    for r in range(2*K*(N-K)+2):
        check_construct(N,r);stats[1]+=1
for N in range(8,14):
    K=(N-4)//4;T=N*(N+1)//2
    for r in range(2*K*(N-K)+2):
        assert value(tuple(range(1,N+1)),T-r)>=0
        stats[2]+=1
for shift,gaps in product(range(4,17),product(range(1,4),repeat=3)):
    # nonconsecutive starts; and all six-element matchings from these pairs
    B=[];a=shift
    for g in gaps:
        B.extend((a,a+g));a+=g+2
    G=sum(gaps)
    for d in range(G,shift-G+min(gaps)+1):
        assert value(tuple(B),d)<=0;stats[3]+=1
print("all checks passed",stats)
