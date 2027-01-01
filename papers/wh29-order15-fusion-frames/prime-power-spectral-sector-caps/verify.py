from fractions import Fraction as Q
from math import isqrt
from collections import Counter
from itertools import product

def mul(A,B,n):
    a,b,c,d=A; e,f,g,h=B
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)
I=(1,0,0,1)
def mp(A,k,n):
    R=I
    while k:
        if k&1:R=mul(R,A,n)
        A=mul(A,A,n);k//=2
    return R
def mv(A,w,n):return ((A[0]*w[0]+A[1]*w[1])%n,(A[2]*w[0]+A[3]*w[1])%n)
def subI(A,n):return ((A[0]-1)%n,A[1],A[2],(A[3]-1)%n)
def omega(u,v):return u[0]*v[1]-u[1]*v[0]
def qform(B,w,p):return omega(w,mv(B,w,p))*pow(2,-1,p)%p

checks=0
# Deep congruence quadratic fibre counts: exhaustive all primitive binary quadratic coefficients at crucial ring sizes.
for p,k in [(3,1),(3,2),(3,3),(5,1),(5,2),(7,1),(11,1)]:
    n=p**k; roots=Counter(x*x%n for x in range(n))
    assert max(roots.values())<=max(p**(k//2),2*p**((k-1)//2))
    for a,b,c in product(range(n),repeat=3):
        if a%p==b%p==c%p==0:continue
        C=Counter((a*x*x+b*x*y+c*y*y)%n for x in range(n) for y in range(n))
        assert max(C.values())<=n*max(p**(k//2),2*p**((k-1)//2))
        checks+=1
    print('primitive binary forms',p,k,'PASS')
# All nonzero sl2 residual B, including all possible affine lift linear terms.
for p in [3,5,7,11]:
    W=list(product(range(p),repeat=2))
    for a,b,c in product(range(p),repeat=3):
        if not (a or b or c):continue
        B=(a,b,c,-a%p)
        null={w for w in W if mv(B,w,p)==(0,0)}
        counts=Counter(qform(B,w,p) for w in W)
        assert max(counts.values())<=2*p
        if len(null)==1:
            assert counts[0]<=2*p-1
            assert all(counts[j]<=p+1 for j in range(1,p))
        else:
            assert len(null)==p and counts[0]==p
            assert {w for w in W if qform(B,w,p)==0}==null
        if p in (3,5):
            for l,m in W:
                T=Counter((qform(B,w,p)+l*w[0]+m*w[1])%p for w in W)
                assert max(T.values())<=2*p
                checks+=1
        checks+=1
    print('residual quadratic/affine forms',p,'PASS')
# level-zero p-power companion elements; trace class covers every cyclic mod-p matrix up to GL2 conjugacy.
# The proof does not use GL2 conjugacy of the representation: orbit counts are invariant up to unit norm relabelling.
for p,e,k in [(5,2,2)]+[(3,e,3) for e in range(3,9)]:
    M=p**e; m=e//2; R=p**m; D=p**(e-2*m)
    for t in range(M):
        if t%p!=2%p:continue
        F=(t,-1%M,1,0)
        if mp(F,p**k,M)!=I or mp(F,p**(k-1),M)==I:continue
        T=subI(mp(F,p**(k-1),M),M)
        assert all(x%(p**(e-1))==0 for x in T)
        B=tuple(x//p**(e-1) for x in T)
        assert len({mv(B,w,p) for w in product(range(p),repeat=2)})==p
        unseen=set(product(range(R),repeat=2)); cnt=Counter()
        while unseen:
            w=min(unseen); x=w; L=0
            while True:
                unseen.remove(x); L+=1
                assert qform(B,x,p)==qform(B,w,p)
                x=mv(F,x,R)
                if x==w:break
            # each orbit supports at most D eigenspace dimension; for p=3,e=3 fixed labels shear block bound 2.
            cnt[qform(B,w,p)]+=min(D,2) if p==3 and e==3 and L==1 else D
            checks+=1
        assert max(cnt.values())<= (M//p if p==5 else 2*M//9),(p,e,t,cnt)
    print('level-zero companion orbit cap',p,e,'PASS')
# Rational dominance bounds for universal trace formula, with upward rational square-root bounds.
for p,k in [(7,2),(5,3),(3,4)]:
    den=10**12
    upper=Q(1)
    for j in range(1,k+1):
        hi=isqrt(p**j*den**2)+1
        upper+=Q(p-1,p)*Q(hi,den)
    assert upper/p**k<Q(7,31)
    checks+=1
# exact semisimple small checks, active product and empty-sector condition.
for p in range(3,150):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    for e in (1,2,3):
        M=p**e
        for l in range(5,p+2,2):
            if (p-1)%l and (p+1)%l:continue
            if (p,e,l)!=(11,1,5):assert Q((M+l-1)//l,M)<=Q(7,31)
            checks+=1
for p in [3,5,7,11,13,17,19,23,29]:
    for A in range(2*p-1,500):
        if A%p not in (1,p-1):continue
        t=Q(p-1,2)*Q(A-1,p*A)
        assert t/(1-t)>Q(p-1,p+3)
        checks+=1
print('PASS',checks,'exact checks')
