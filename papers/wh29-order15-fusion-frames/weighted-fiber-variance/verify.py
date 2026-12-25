from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
N=100000
def factor(n):
    d=2;f=[]
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0:n//=d;e+=1
            f.append((d,e))
        d+=1 if d==2 else 2
    if n>1:f.append((n,1))
    return f
ct=Counter()
for d in range(17,N+1,2):
    fs=factor(d)
    if len(fs)<2 or fs[0][0]<5:continue
    q,e=fs[-1];A=d//q
    if e!=1 or not q+2<A<=2*q-3:continue
    if A<2*q-3:assert 3*(A*q+1)>(A+2)*(A+q)
    else:
        assert 3*(A*q+1)==(A+2)*(A+q)
        assert F(2*q-1,q-1).denominator>1
        ct['boundary']+=1
    if len(fs)>=3:
        assert all((p**e)**2<d for p,e in fs)
        ct['genuinely_nondominant']+=1
    else:
        assert A*A>d
        ct['dominant_cofactor']+=1
print('census',dict(ct))
num=0
for p in [5,7,11,13,17,19,23,29,31]:
    eta=next(x for x in range(1,p) if pow(x,(p-1)//2,p)==p-1)
    for a,b in product(range(p),repeat=2):
        C=Counter((x*x%p,(x*y+a*x+b*y)%p) for x,y in product(range(p),repeat=2))
        assert sum(v*v for v in C.values())==3*p*p-2*p and max(C.values())<=p+1
        E=Counter(((x*x+eta*y*y+a*x-eta*b*y)%p,(2*x*y+b*x-a*y)%p) for x,y in product(range(p),repeat=2))
        assert sum(v*v for v in E.values())==2*p*p-1 and max(E.values())<=4
        num+=2*p*p
    S=Counter((x*x%p,y*y%p) for x,y in product(range(p),repeat=2))
    assert sum(v*v for v in S.values())==(2*p-1)**2 and max(S.values())<=4
    num+=p*p
    assert F((p-1)**2,4*p**3)>=F(p-3,4*p*(2*p-1))
print('exact field evaluations',num)
examples=[(5,10,2819,3319),(7,8,1427,3947),(11,6,1033,1693),(13,6,1559,3067),(17,5,1087,1291),(19,5,683,3571),(23,5,2207,2897),(41,3,163,409)]
for p,e,a,b in examples:
    assert all(factor(q)==[(q,1)] for q in (p,a,b))
    assert a%p in (1,p-1) and b%p in (1,p-1) and a!=b
    L,D=p**e,a*b;d=L*D
    m=((a+p-1)//p)*((b+p-1)//p)
    X=F(2*p*p-1,p**4);Y=F(4*(p*p-1),p*p*(d+1));Z=F(m*(L+D),d+1)
    assert X-Y-Z>0 and (X-Y-Z)**2>4*Y*Z
    assert D<L<3*D
    print('exact ratio',p,e,a,b,F(L,D),'bound PASS')
assert F(23**5,2207*2897)<F(1007,1000)
print('ALL PASS')

