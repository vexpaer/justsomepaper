"""Independent finite exact rational sanity checks; not a proof of the eventual threshold."""
from fractions import Fraction as F
import random
from itertools import product
rng=random.Random(20261229)
counts={}
def check(key, v):
    assert v, key
    counts[key]=counts.get(key,0)+1
# Rational symmetric elimination; zero diagonal but nonzero off-diagonal is
# treated by a congruence replacing e_i by e_i+e_j before pivoting.
def inertia(M):
    A=[list(map(F,row)) for row in M]; pos=neg=zero=0
    while A:
        n=len(A)
        k=next((i for i in range(n) if A[i][i]),None)
        if k is None:
            ij=next(((i,j) for i in range(n) for j in range(i+1,n) if A[i][j]),None)
            if ij is None:
                zero+=n;break
            i,j=ij
            for h in range(n):A[i][h]+=A[j][h]
            for h in range(n):A[h][i]+=A[h][j]
            k=i
        A[0],A[k]=A[k],A[0]
        for row in A:row[0],row[k]=row[k],row[0]
        d=A[0][0];assert d
        pos+=d>0;neg+=d<0
        A=[[A[i][j]-A[i][0]*A[0][j]/d for j in range(1,n)] for i in range(1,n)]
    return pos,neg,zero
def components(A):
    unseen=set(range(len(A))); out=[]
    while unseen:
        stack=[unseen.pop()];c=list(stack)
        while stack:
            i=stack.pop()
            ns=[j for j in unseen if A[i][j]]
            for j in ns:unseen.remove(j);c.append(j);stack.append(j)
        out.append(c)
    return out
graphs=psd=negative=0
for _ in range(2500):
    n=rng.randint(2,9)
    A=[[0]*n for _ in range(n)]
    p=rng.choice([.1,.2,.4,.6])
    for i in range(n):
        for j in range(i):A[i][j]=A[j][i]=int(rng.random()<p)
    t=[F(rng.choice([2,3,4,5,6,8,10,12]),2) for i in range(n)]
    L=[[t[i] if i==j else -2*A[i][j] for j in range(n)] for i in range(n)]
    G=[[x+1 for x in row] for row in L]
    ip,in_,iz=inertia(L);gp,gn,gz=inertia(G);graphs+=1
    check("rank one inertia",in_-1<=gn<=in_ and abs(gp+gn-ip-in_)<=1)
    comps=components(A)
    ins=[inertia([[L[i][j] for j in c] for i in c]) for c in comps]
    check("block inertia",tuple(map(sum,zip(*ins)))==(ip,in_,iz))
    if not gn:
        psd+=1
        check("at most one negative",in_<=1)
        if not in_:
            for c,a in zip(comps,ins):
                check("PSD component nullity",a[2]<=1 and (not a[2] or len(c)>=2))
            check("PSD exact rank",gp==ip+int(iz>0))
        else:
            negative+=1
            check("negative excludes other singular components",all(a[2]==0 for a in ins if a[1]==0))
# Unequal length pair lower construction: exact rational coordinate vectors.
for m in range(1,31):
    a=[F(rng.randint(2,7),rng.randint(2,7)) for _ in range(m)]
    vs=[]
    for j,q in enumerate(a):
        for b in [q,-2/q]:
            v=[F(0)]*(m+1);v[0]=1;v[j+1]=b;vs.append(v)
    for i,j in product(range(2*m),repeat=2):
        if i==j:continue
        dot=sum(x*y for x,y in zip(vs[i],vs[j]))
        check("pair overlap",dot==(-1 if i//2==j//2 else 1))
    # Kernel and rank of pair blocks exactly checkable independent of floating point.
    for q in a:
        check("singular positive pair",inertia([[q*q,-2],[-2,4/(q*q)]])==(1,0,1))
# Low-length inverse formula, using an independent exact elimination to solve Gx=s.
for _ in range(1200):
    r=rng.randint(2,15);t=[F(rng.randint(1,15),10) for _ in range(r)]
    s=[rng.choice([-1,1]) for _ in range(r)]
    M=[[F(1)+t[i] if i==j else F(1) for j in range(r)]+[F(s[i])] for i in range(r)]
    for i in range(r):
        p=M[i][i];M[i]=[x/p for x in M[i]]
        for j in range(r):
            if j!=i:
                a=M[j][i];M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    q=sum(F(s[i])*M[i][-1] for i in range(r))
    U=sum(1/x for x in t);b=min(sum(1/t[i] for i in range(r) if s[i]==k) for k in [-1,1])
    check("short inverse Gram",q==(U+4*b*(U-b))/(1+U))
    if not b:check("short all same sign",0<q<1)
print("Graph cases:",graphs,"PSD grams:",psd,"PSD with negative L:",negative)
print(counts)
print("Total exact supporting checks:",sum(counts.values()))
