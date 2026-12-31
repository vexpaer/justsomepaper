from itertools import product,permutations
from fractions import Fraction as F
from collections import Counter
# Weyl-adjoint twirl over qutrit projective Clifford elements.
V=[(a,b) for a,b in product(range(3),repeat=2) if (a,b)!=(0,0)]
SL=[(a,b,c,d) for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3==1]
assert len(SL)==24
checks=1
def act(S,v):
    a,b,c,d=S;x,y=v
    return ((a*x+b*y)%3,(c*x+d*y)%3)
def sym(u,v):return (u[0]*v[1]-u[1]*v[0])%3
# R maps a Weyl operator D_v to omega^(sym(w,Sv)) D_Sv.
# Average R E_ij R^* over 216 elements, using integral cyclotomic counts.
for i,j in product(V,repeat=2):
    C={}
    for S in SL:
        u,v=act(S,i),act(S,j)
        for w in product(range(3),repeat=2):
            x=C.setdefault((u,v),[0,0,0])
            x[(sym(w,u)-sym(w,v))%3]+=1
            checks+=1
    for u,v in product(V,repeat=2):
        x=C.get((u,v),[0,0,0])
        assert (x[0]-x[2],x[1]-x[2])==((27 if i==j and u==v else 0),0)
        checks+=1
def matchings(z):
    if not z:
        yield ();return
    a,*r=z
    for b in r:
        for rest in matchings([c for c in r if c!=b]):yield ((a,b),)+rest
def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
perm=list(permutations(range(3)))
# Direct E on integer, unnormalized Bell products with all perfect matchings.
for m in range(1,5):
    count=0
    for M in matchings(list(range(2*m))):
        total=0
        for P in product(perm,repeat=m):
            a=[None]*(2*m)
            for (i,j),p in zip(M,P):a[i]=a[j]=p
            total+=__import__('math').prod(sign(p) for p in a)
            checks+=1
        assert total==6**m
        assert F(total**2,3**(3*m))==F(4,3)**m
        count+=1;checks+=2
    assert count==__import__('math').prod(range(1,2*m,2))
    print('m',m,'matchings',count)
# Depolarizing mixture: traceless M=eta I, exact Choi purity identity.
for j in range(101):
    e=F(j,100)
    eig=[(1+8*e)/9]+[(1-e)/9]*8
    assert sum(eig)==1
    assert sum(v*v for v in eig)==(1+8*e*e)/9
    assert F(8)*e*e<=8
    checks+=3
# Four-site perfect qutrit tensor is not an optimizer despite flat pair marginals.
S=[(i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3),repeat=2)]
for i in range(4):
    for j in range(i):
        assert len({(a[i],a[j]) for a in S})==9
        checks+=1
def eps(t): return sign(t) if len(set(t))==3 else 0
total=0
for a,b,c in product(S,repeat=3):
    total+=__import__('math').prod(eps(t) for t in zip(a,b,c))
    checks+=1
assert total==0
checks+=1
print(checks,'exact assertions and term evaluations passed')
