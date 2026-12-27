"""Exact finite audit of the fiber-covering corollary for OEIS A395523."""
from collections import Counter, deque

BASE=[0,1,1,2,3,5,8,13,21,10,7,17,0,17,17,10,3,13,16,5,21,2,23,1]
def fib_pair(n,m):
    if n==0:return 0,1%m
    a,b=fib_pair(n//2,m)
    c=a*(2*b-a)%m
    d=(a*a+b*b)%m
    return (d,(c+d)%m) if n%2 else (c,d)
def matmul(a,b,m):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))%m for j in range(2)) for i in range(2))
def matpow(n,m):
    a=((1,1),(1,0));b=((1,0),(0,1))
    while n:
        if n%2:b=matmul(b,a,m)
        a=matmul(a,a,m);n//=2
    return b
def depth_and_cycles(f):
    n=len(f);deg=[0]*n
    for j in f:deg[j]+=1
    q=deque(j for j in range(n) if deg[j]==0);order=[]
    while q:
        j=q.popleft();order.append(j);s=f[j];deg[s]-=1
        if deg[s]==0:q.append(s)
    depth=[0]*n
    for j in reversed(order):depth[j]=1+depth[f[j]]
    return depth
base_depth=depth_and_cycles(BASE)
base_indeg=Counter(BASE)
assert Counter(base_depth)=={0:5,1:7,2:4,3:6,4:2}
# A separate 2x2 matrix implementation checks the full lifting congruence
# for a much larger exponent range than finite functional graph enumeration.
A=((4,3),(3,1))
for e in range(1,81):
    m=5**(e+1)
    assert matpow(24*5**e,m)==tuple(tuple((int(i==j)+5**e*A[i][j])%m for j in range(2)) for i in range(2))
assert matpow(24,24)==((1,0),(0,1))
for r in range(24):
    assert sorted(fib_pair(r+24*j,5)[0] for j in range(5))==list(range(5))
for r in range(20):
    f,g=fib_pair(r,5)
    assert (f+3*g)%5 !=0
total=0
for e in range(7):
    p=5**e;M=24*p;f=[];a,b=0,1
    for k in range(M):
        f.append(a);a,b=b,(a+b)%M
    assert (a,b)==(0,1)
    # Independent fast-doubling computation on all small residues and
    # deterministic samples of larger residues.
    sample=range(M) if e<=4 else range(0,M,97)
    for x in sample:assert f[x]==fib_pair(x,M)[0]
    for r in range(24):
        seen=bytearray(p)
        for j in range(r,M,24):
            y=f[j];assert y%24==BASE[r]
            k=y//24;assert not seen[k];seen[k]=1
        assert all(seen)
    indeg=Counter(f)
    assert all(indeg[x]==base_indeg[x%24] for x in range(M))
    depth=depth_and_cycles(f)
    assert all(depth[x]==base_depth[x%24] for x in range(M))
    image=set(range(M));expected=[24,13,9,6,5,5,5]
    bas=set(range(24));pre=[1]*M;base_pre=[1]*24
    divs=(1,2,3,4,6,8,12,24)
    for t in range(len(expected)):
        assert len(image)==expected[t]*p
        assert all(pre[x]==base_pre[x%24] for x in range(M))
        for d in divs:
            n=d*p
            assert len({x%n for x in image})==len({r%d for r in bas})*p
            # Compare the full projected output multiplicities on the input
            # residue space mod M to their 24-state source.
            proj=[0]*n
            for x in range(M):proj[x%n]+=pre[x]
            bproj=[0]*d
            for r in range(24):bproj[r%d]+=base_pre[r]
            assert all(proj[y]==bproj[y%d] for y in range(n))
        image={f[x] for x in image};bas={BASE[x] for x in bas}
        nxt=[0]*M;bn=[0]*24
        for x in range(M):nxt[f[x]]+=pre[x]
        for x in range(24):bn[BASE[x]]+=base_pre[x]
        pre,base_pre=nxt,bn
    total+=M
    print(f"e={e}: {M} states, images {[v*p for v in expected[:5]]}, depths {[Counter(base_depth)[i]*p for i in range(5)]}")
print(f"PASS: {total} states, 80 exact matrix congruences, 7 iterated preimage distributions per exponent")
