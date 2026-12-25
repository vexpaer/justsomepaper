from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from verify import coefficient
import random

def gram(rows):
    norm=lambda u:sum(x*x for x in u)
    return [[sum(a*b for a,b in zip(u,v))**2/(norm(u)*norm(v)) if i!=j else F(0)
             for j,v in enumerate(rows)] for i,u in enumerate(rows)]
def rot(v,p,q):
    a,b,c=v
    return (p*a-q*b,q*a+p*b,c)
base=[(F(1),F(0),F(0)),(F(0),F(1),F(0)),(F(0),F(0),F(1))]
tetra=[tuple(map(F,v)) for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
def sparse(n):
    m=F(n,3);d=4-m
    # In each of two planes, three same vectors and one opposite tilt.
    s=d*(1-d)/(9+3*(1-2*d))
    t=d-3*s
    assert 3*s+t==d and 9*s*(1-s)==t*(1-t)
    w=(1-s)*(1-t)+s*t-6*s*(1-s)
    p=[s]*3+[t]
    C=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if i<8 and j<8:
                v=(F(1) if i%4<3 and j%4<3 else w) if i//4==j//4 else p[i%4]*p[j%4]
            elif j<8: v=p[j%4]
            else: v=F(1)
            C[i][j]=C[j][i]=v
    V=3*s*(1-s)+t*(1-t)
    return C,m-V,s,t

def counts(C,A):
    n=len(C);r=F(n,3)-1; K,gamma=coefficient(n,A);B=n-A
    assert all(row[i]==0 and all(0<=x<=1 for x in row) and sum(row)<=r for i,row in enumerate(C))
    W=sum(C[i][j] for i in range(A) for j in range(A,n))
    # Exact DP separates crossing and noncrossing.
    dp={(1<<i,i,False):F(1) for i in range(n)}
    updates=0
    for _ in range(7):
        nxt={}
        for (mask,i,has),v in dp.items():
            for j in range(n):
                if mask>>j&1 or not C[i][j]:continue
                key=(mask|1<<j,j,has or ((i<A)!=(j<A)))
                nxt[key]=nxt.get(key,F(0))+v*C[i][j];updates+=1
        dp=nxt
    cross=sum(v for (_,_,has),v in dp.items() if has)
    nc=sum(v for (_,_,has),v in dp.items() if not has)
    assert cross<=K*(W-gamma*W**2/(A*B)), (n,A,cross,W)
    assert nc<= (368 if B==8 else 0)
    return updates,cross,nc,W

rng=random.Random(27)
checks=0; updates=0
for n,A in ((10,3),(11,4),(12,4)):
    if n<12:
        C,h,s,t=sparse(n)
        assert all(sum(row)==F(n,3)-1 for row in C)
        if n==11:
            assert h>=F(11,3)-F(533,2000)
            # h is a Rayleigh quotient; it lower-bounds the true top eigenvalue.
            print('Explicit nonvacuous n=11 high-h frame:', 's=',s,'t=',t,'h>=',h)
        for _ in range(4):
            p=list(range(n));rng.shuffle(p)
            M=[[C[i][j] for j in p] for i in p]
            u,*_=counts(M,A);checks+=1;updates+=u
    for k in range(3):
        # Real rational-coordinate tight frames, Gram entries exact after normalization.
        pp,qq=[(F(1),F(0)),(F(3,5),F(4,5)),(F(5,13),F(12,13))][k]
        rows=(base+list(map(lambda v:rot(v,pp,qq),base))+tetra if n==10 else
              base+tetra+list(map(lambda v:rot(v,pp,qq),tetra)) if n==11 else
              base*3+list(map(lambda v:rot(v,pp,qq),base)))
        assert len(rows)==n
        norm=lambda u:sum(x*x for x in u)
        for i in range(3):
            for j in range(3):
                assert sum(v[i]*v[j]/norm(v) for v in rows)==(F(n,3) if i==j else 0)
        C=gram(rows)
        p=list(range(n));rng.shuffle(p)
        M=[[C[i][j] for j in p] for i in p]
        u,*_=counts(M,A);checks+=1;updates+=u
    # Non-frame symmetric rows: sparse integer entries scaled to max row cap.
    for _ in range(4):
        C=[[F(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):
                C[i][j]=C[j][i]=F(rng.randrange(0,5),5)
        factor=min(F(1),(F(n,3)-1)/max(map(sum,C)))
        C=[[factor*x for x in row] for row in C]
        u,*_=counts(C,A);checks+=1;updates+=u
print('Exact independent path DP:',checks,'matrices;',updates,'weighted transitions; all crossing/noncrossing certificates PASS.')
