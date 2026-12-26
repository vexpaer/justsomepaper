from functools import lru_cache
from itertools import product
import random
def solve(a,q,r):
    a=tuple(a)
    @lru_cache(None)
    def f(S,q,r):
        if not S:return (-q,-r)
        if len(S)==1 and q==1:return (0,S[0]-r)
        vals=[]
        for x in S:
            T=tuple(y for y in S if y!=x)
            if q==0:
                z=f(T,1,x-r);vals.append((-z[0],-z[1]))
            elif x>=r:
                z=f(T,0,x-r);vals.append((-z[0],-z[1]))
            else:
                for y in T:
                    z=f(tuple(z for z in T if z!=y),1,x+y-r)
                    vals.append((-z[0],-z[1]))
        return max(vals)
    return f(a,q,r)
def pairs(ds):
    a=[];c=0
    for d in ds:a.extend([c,c+1]);c+=d
    a.extend([c,c+1]);return a
check=0
for m in range(2,6):
    dss=list(product(range(2,5),repeat=m-1)) if m<5 else [tuple(random.Random(i).randint(2,7) for _ in range(m-1)) for i in range(12)]
    for ds in dss:
        S=pairs(ds)
        for k,cap in [(1,-1),(2,0),(3,-1)]:
            r=m-k
            if k==3 and m<4:continue
            assert solve(S,0,r)<=(0,cap),(S,r,solve(S,0,r))
            check+=1
        if m==3:assert solve(S,0,0)<=(0,1);check+=1
print("Boundary minimax checks",check,"PASS")
n=0
for c,d,g in product(range(3),range(2,7),range(1,6)):
    S=[c,c+1,c+d,c+d+g]
    assert solve(S,0,g)<=(0,-1)
    n+=1
for a,b,t in product(range(3),range(2,5),range(2,5)):
    b+=a;t+=b
    assert solve([a,a+1,b,b+1,t],1,t+1)<=(0,-1)
    n+=1
print("Auxiliary subgame checks",n,"PASS")
