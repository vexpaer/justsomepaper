from array import array
from collections import Counter,defaultdict
from random import Random

def v5(n):
    if not n:return 10**9
    n=abs(n);v=0
    while n%5==0:n//=5;v+=1
    return v
def fib(n,m):
    def fd(n):
        if n==0:return 0,1
        a,b=fd(n//2);c=a*(2*b-a)%m;d=(a*a+b*b)%m
        return (d,(c+d)%m) if n&1 else (c,d)
    return fd(n)[0]
def pred(r,z,e):
    if r==0:
        if not z:return 1
        v=v5(z)
        return 4*5**(e-1 if v==0 else max(0,e-v-3))
    d=1+v5(z*(z*z-1)*(z*z-25))
    return (2 if r in (13,17) else 1)*5**max(0,e-d)
def period_table_formula(e):
    # direct shell counts (counts of cycles, not periodic vertices)
    even=Counter({1:1})
    if e:
        even[4*5**(e-1)]+=1
        for nu in range(1,e):
            even[4*5**max(0,e-nu-3)]+=5**min(e-nu-1,2)
    odd=Counter()
    if e==0:odd[1]=1
    else:
        odd[5**max(0,e-1)]+=2
        for t in range(1,e):
            L=5**max(0,e-1-t);odd[L]+=2*4*5**(e-t-1)//L
        odd[1]+=2
        if e==1:odd[1]+=1
        else:
            L=5**max(0,e-4);odd[L]+=2*5**(e-2)//L
            for t in range(1,e-1):
                L=5**max(0,e-4-t);odd[L]+=3*4*5**(e-t-2)//L
            odd[1]+=3
    return even,odd
checks=0;vertices=0
for e in range(8):
    M=24*5**e;mod=5**e;xs=array('I');a,b=0,1
    for x in range(M):xs.append(a);a,b=b,(a+b)%M
    assert (a,b)==(0,1);vertices+=M
    seen=bytearray(M);dist=defaultdict(Counter)
    for r in (0,1,5,13,17):
        for x in range(r,M,24):
            if seen[x]:continue
            y=x;path=[]
            while not seen[y]:
                seen[y]=1;path.append(y);y=xs[y]
            assert y==x
            for z in path:
                assert pred(z%24,z%mod,e)==len(path)
                checks+=1
            dist[r][len(path)]+=1
    even,odd=period_table_formula(e)
    assert dist[0]==even
    assert dist[1]==dist[5]==odd
    assert dist[13]==Counter({2*k:v for k,v in odd.items()})
    assert not dist[17]
    if e>=5:
        assert sum(sum(t.values()) for t in dist.values())==949*e-3304
        assert dist[0][1]+dist[1][1]+dist[5][1]==771
    print('e',e,'even',dict(sorted(even.items())),'odd',dict(sorted(odd.items())),'total cycles',sum(sum(t.values()) for t in dist.values()))
# Independent arbitrary large modular displacement check. Construct CRT indices in
# the two branches, compute Fibonacci by fast doubling, and compare truncated valuations.
rng=Random(395523);large=0
for e in (9,15,25,40,80):
    M=24*5**e;mod=5**e
    vals=[0,1,5,-1,-5,2,3,4,24]
    for t in range(1,e):
        vals.extend([5**t,1+5**t,-1+5**t,5+5**t,-5+5**t])
    vals += [rng.randrange(mod) for _ in range(80)]
    for z in vals:
        for r in (0,1,5,13,17):
            x=r+24*((z-r)*pow(24,-1,mod)%mod)
            if r==0:
                y=x
                for j in range(4):y=fib(y,M)
                expected=1 if z%5 else 3+v5(z)
            else:
                y=fib(x,M);expected=1+v5(z*(z*z-1)*(z*z-25))
            got=v5((y-x)%mod)
            assert min(got,e)==min(expected,e),(e,r,z,got,expected)
            large+=1
print('ALL PASS',vertices,'full graph vertices;',checks,'attractor period checks;',large,'large independent fast-doubling displacement checks')
