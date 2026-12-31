"""Integer / rational checks for output and twirled equality formulas.
No numerical diagonalization or optimization is used.
"""
from itertools import permutations, product
from fractions import Fraction as F
from math import comb
from collections import Counter
checks = 0
def eq(a,b):
    global checks
    assert a == b, (a,b)
    checks += 1
# Gaussian integer multiplication by exponent of i. In the Bell numerator
# each amplitude is i^p; the denominator is sqrt(3).
def gauss(p):
    return ((1,0),(0,1),(-1,0),(0,-1))[p%4]
def bell_density_num(perm, phase, a,b,c,d):
    if b!=perm[a] or d!=perm[c]: return 0,0
    return gauss(phase[a]-phase[c])
# Verify 12*Phi^tensor2(Q)=I+3 Q^T for all signed/complex phased
# permutation Bell states, entrywise, directly via partial traces.
for p in permutations(range(3)):
    for ph in product(range(4), repeat=3):
        for a,b,c,d in product(range(3), repeat=4):
            re,im=bell_density_num(p,ph,c,d,a,b)
            t1=[sum(bell_density_num(p,ph,i,d,i,b)[k] for i in range(3)) for k in range(2)]
            t2=[sum(bell_density_num(p,ph,c,i,a,i)[k] for i in range(3)) for k in range(2)]
            # X=Qnum/3; multiplying channel output by 12 gives 3 I - partial trace terms + Xnum^T.
            direct=(3*(a==c and b==d)-(a==c)*t1[0]-(b==d)*t2[0]+re,
                    -(a==c)*t1[1]-(b==d)*t2[1]+im)
            eq(direct,((a==c and b==d)+re,im))
print("two-site channel entries", checks)
def matchings(xs):
    if not xs:
        yield ();return
    a,*rest=xs
    for b in rest:
        for rec in matchings([c for c in rest if c!=b]):
            yield ((a,b),)+rec
def amps(n,M,u,site):
    out={}
    for idx in product(range(3),repeat=len(M)):
        arr=[0]*n;phase=0
        if site is not None: arr[site]=u
        for i,((a,b),v) in enumerate(zip(M,idx)):
            arr[a]=v;arr[b]=(v+1+i)%3;phase+=(i+1)*v
        out[tuple(arr)]=phase%4
    return out
def swap_moment(A,B,n,mask):
    counter=Counter()
    for a,pa in A.items():
        for b,pb in B.items():
            x=tuple(b[i] if mask>>i&1 else a[i] for i in range(n))
            y=tuple(a[i] if mask>>i&1 else b[i] for i in range(n))
            if x in A and y in B:
                counter[(A[x]+B[y]-pa-pb)%4]+=1
    eq(counter[1],counter[3])
    return F(counter[0]-counter[2],len(A)*len(B))
num=0
laws={}
for n in range(1,7):
    for site in ([None] if n%2==0 else range(n)):
        for M in matchings([i for i in range(n) if i!=site]):
            num+=1
            A,B=amps(n,M,0,site),amps(n,M,1 if site is not None else 0,site)
            moms=[]
            for mask in range(1<<n):
                pred=F(1)
                if site is not None and mask>>site&1: pred=F(0)
                for a,b in M:
                    if ((mask>>a)^(mask>>b))&1:pred*=F(1,3)
                z=swap_moment(A,B,n,mask);eq(z,pred);moms.append(z)
            total=F(0);support=set()
            for sign in range(1<<n):
                # sign bit = negative eigenvalue; invert the swap moments.
                direct=sum((-1)**((sign & mask).bit_count())*mv
                           for mask,mv in enumerate(moms))/ (1<<n)
                pred=F(1,2) if site is not None else F(1)
                for a,b in M:
                    sa,sb=(sign>>a)&1,(sign>>b)&1
                    pred*=F(0) if sa!=sb else F(1,3) if sa else F(2,3)
                eq(direct,pred);total+=direct
                if direct>0: support.add(sign)
                if sign==(1<<n)-1:
                    eq(direct,F(1,3**len(M))*(F(1,2) if site is not None else 1))
            eq(total,F(1))
            laws.setdefault(n,[]).append(support)
for n, supports in laws.items():
    for i,A in enumerate(supports):
        for j,B in enumerate(supports):
            if i!=j: eq(bool(B-A),True)
    count=1
    for k in range(n if n%2 else n-1,0,-2): count*=k
    eq(len(supports),count)
print("matching laws",num,"cumulative exact checks",checks)
for m in range(1,21):
    spectrum=[(F(1,3**m*4**j),comb(m,j)*8**j) for j in range(m+1)]
    eq(sum(k for x,k in spectrum),9**m)
    eq(sum(x*k for x,k in spectrum),F(1))
    for k in range(11):
        s=[F(k,10),F(10-k,10),F(0)]
        odd=[(x*(1-y)/2,c) for x,c in spectrum for y in s]
        eq(sum(c for _,c in odd),3*9**m)
        eq(sum(x*c for x,c in odd),F(1))
        eq(max(x for x,c in odd),F(1,2*3**m))
print("PASS", checks,"exact equalities")
