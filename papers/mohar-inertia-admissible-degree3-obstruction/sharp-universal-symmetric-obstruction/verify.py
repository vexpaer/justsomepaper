from math import comb
from collections import Counter
import time
start=time.monotonic()
counts=Counter()
def fall(t,j):
    z=1
    for i in range(j): z*=t-i
    return z
def check(g):
    q=len(g)-1;a=q-1
    c=[sum((-1)**(k-j)*comb(k,j)*g[j] for j in range(k+1)) for k in range(q+1)]
    if c[q]<=0:return
    s=max(k for k in range(q) if c[k]<0)
    w=sorted((a-u,(-1)**(q+u)*(g[u]-g[u+1])*comb(a,u)) for u in range(a) if g[u]!=g[u+1])
    assert w
    roots=[1] if w[0][1]>0 else []
    for (t,x),(v,y) in zip(w,w[1:]):
        if x*y<0: roots.append(t+v)
    k=len(roots)
    assert 2*k<=q
    b=[1]
    for i,r in enumerate(roots):
        assert r>=2*i
        b=[(2*b[j-1] if j else 0)+((2*j-r)*b[j] if j<len(b) else 0) for j in range(len(b)+1)]
    assert all((-1)**(k-j)*x>=0 for j,x in enumerate(b))
    assert all((-1)**(k+1)*x*__import__('math').prod(2*t-r for r in roots)>0 for t,x in w)
    M=[sum(x*fall(t,j) for t,x in w) for j in range(k+1)]
    c[q]+=g[q-1]
    assert all(M[j]==(-1)**j*fall(a,j)*c[q-j] for j in range(k+1))
    assert (-1)**k*sum(x*y for x,y in zip(b,M))<0
    assert q-s<=k
    assert s>=(q+1)//2
    counts[q]+=1
for q in range(2,17):
    for mask in range(1<<q):
        check([(mask>>j)&1 for j in range(q)]+[0])
print('Exact exhaustive admissible tests by q:',dict(counts))
print('Total:',sum(counts.values()),'elapsed seconds:',round(time.monotonic()-start,2))
