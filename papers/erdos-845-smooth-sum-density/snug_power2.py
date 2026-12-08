"""Replayable exact construction for distinct powers 2^i p^j of ratio below ceil_pow2(p).
No external dependencies. The main theorem concerns all odd integers p>=3, not only primes.
"""
from random import Random
from itertools import product
from sys import argv

def ceil_div(a,b):
    return -(-a//b)

def rows(p,x):
    L=[];S=[];z=1
    while True:
        s=1<<(ceil_div(x,z)-1).bit_length()
        L.append(z*s);S.append(s)
        if s==1: return L,S
        z*=p

def canonical(p,x,n):
    L,S=rows(p,x)
    C=[0]*len(L);r=[0]*len(L);m=0;z=p**(len(L)-1)
    for j in range(len(L)-1,0,-1):
        r[j]=S[j-1]//S[j]
        assert (n-m)%S[j]==0
        C[j]=(((n-m)//S[j])*pow(z,-1,r[j]))%r[j]
        m+=C[j]*L[j];z//=p
    assert (n-m)%S[0]==0
    return L,S,r,C,m

def solve(p,n):
    assert p>=3 and p%2==1 and n>=1
    P=1<<p.bit_length()
    lo,hi=1,n+1
    while hi-lo>1:
        x=(hi+lo)//2
        if canonical(p,x,n)[-1]<=n:lo=x
        else:hi=x
    L,S,r,c,m=canonical(p,lo,n)
    hi_data=canonical(p,hi,n)
    hi_min=hi_data[-1]
    if len(hi_data[0])>len(L):
        L.append(p*L[-1]); S.append(1); r.append(1); c.append(0)
    assert m<=n<hi_min and (hi_min-n)%S[0]==0
    z=(n-m)//S[0]; J=len(L)-1
    B=[(1<<(((P*lo-1)//w).bit_length()))-1 for w in L]
    K=[0]*(J+2)
    for j in range(J,0,-1):
        assert B[j]>=r[j]-1
        assert j==J or B[j]>=p-1
        K[j]=(B[j]+p*K[j+1]-c[j])//r[j]
    assert 0<=z<=B[0]+p*K[1]
    e=max(0,ceil_div(z-B[0],p))
    D=[z-p*e]
    for j in range(1,J+1):
        d=c[j]+r[j]*e
        e=max(0,ceil_div(d-B[j],p));assert e<=K[j+1]
        D.append(d-p*e)
    sol=[]
    for w,d,b in zip(L,D,B):
        assert 0<=d<=b
        for h in range(d.bit_length()):
            if d>>h&1:sol.append(w<<h)
    ans=sorted(sol)
    assert sum(ans)==n and len(ans)==len(set(ans)) and lo<=ans[0]<=ans[-1]<P*lo
    return ans

def exact_interval_replay(p,x):
    P=1<<p.bit_length()
    L,S=rows(p,x)
    A=[w<<j for w in L for j in range(((P*x-1)//w).bit_length())]
    u=1
    for w in A:u |= u<<w
    check=[[] for _ in range(S[0])]
    for n in range(sum(A)+1):
        if u>>n&1:check[n%S[0]].append(n)
    for a,V in enumerate(check):
        assert V and V==list(range(V[0],V[-1]+1,S[0]))
        assert canonical(p,x,a)[-1]==V[0]
    return len(check)

def tests():
    r=Random(845)
    calls=0
    for p in range(3,52,2):
        for n in range(1,2001):
            solve(p,n);calls+=1
    for p,n_bit in product([3,5,7,9,17,31,35,511,2**40-1,2**70+1],[32,64,128,200,512]):
        for _ in range(12):
            solve(p,r.randrange(1,1<<n_bit));calls+=1
    r_cases=0
    for p in range(3,20,2):
        for x in range(1,151):
            r_cases+=exact_interval_replay(p,x)
    print('constructive tests',calls,'independent exhaustive residue-fiber checks',r_cases)
if __name__=='__main__':
    if len(argv)==3: print(solve(int(argv[1]),int(argv[2])))
    else: tests()
