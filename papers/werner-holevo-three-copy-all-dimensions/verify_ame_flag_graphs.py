from itertools import combinations,product
from fractions import Fraction as Q
from math import comb
from random import Random
def span(vecs,n,d):
    span0={(0,)*n}
    for v in vecs:
        span0={tuple((a+j*b)%d for a,b in zip(u,v)) for u in span0 for j in range(d)}
    return span0
def allsets(n,t):return tuple(combinations(range(n),t))
def column(A,k):return tuple(row[k] for row in A)
def make(n,p):
    random=Random(197*n+p)
    E=tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
    for _ in range(3000):
        A=[[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):A[i][j]=A[j][i]=random.randrange(p)
        if all(len(span([tuple(A[i][j] for i in range(n) if i not in U) for j in U],n-len(U),p))==p**len(U) for U in allsets(n,n//2)):
            return A,E
    raise RuntimeError('No AME witness found')
num=0
for n,d in [(4,3),(5,3),(6,3),(5,5),(6,5)]:
    A,E=make(n,d);m=n//2
    C=tuple(column(A,j) for j in range(n))
    def W(U):return span([E[j] for j in U]+[C[j] for j in U],n,d)
    allv=list(product(range(d),repeat=n))
    q={}
    for t in range(m+1):
        counts=dict.fromkeys(allv,0)
        for U in allsets(n,t):
            S=W(U);assert len(S)==d**(2*t)
            for v in S:counts[v]+=1
        q[t]=counts
    for t in range(m+1):
        r=max(0,2*t-m)
        for v in allv:
            assert (n-r)*q[t][v]*comb(n,r) <= ((t-r)*comb(n,r)+(n-t)*q[r][v])*comb(n,t)
            num+=1
    # Direct graph-basis evaluation of sign-weighted support projections.
    if n<=5:
        c=[((-1)**k)*Q(d)**(-min(k,n-k)) for k in range(n+1)]
        vals=[]
        for v in allv:
            vals.append(sum(c[k]*(q[n-k][v] if n-k<=m else comb(n,k)) for k in range(n+1))/2**n)
        assert all(x>=0 for x in vals)
        assert max(vals)<(2*(1-Q(1,d)))**m/2**n
print('exact graph-basis support flag inequalities',num)
