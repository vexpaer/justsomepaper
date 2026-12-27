from math import isqrt, prod, gcd
from collections import Counter
from itertools import product
from fractions import Fraction as Q
def factor(d):
    f=[]; q=3
    while q*q<=d:
        a=0
        while d%q==0:
            a+=1; d//=q
        if a: f.append((q,a))
        q+=2
    if d>1:f.append((d,1))
    return f
dcount=dom=ex=pp=rad=old=pc3=0
for d in range(3,20001,2):
    f=factor(d); dcount+=1
    R=prod(p*(p*p-1) for p,a in f)
    ambient=prod(p**(3*a-2)*(p*p-1) for p,a in f)
    assert ambient%R==0
    rad+=1
    for p,a in f:
        P=p**a; D=d//P
        independent=p>=5 and all((q*q-1)%p!=0 for q,b in f if q!=p)
        if p>=5 and p==max(q for q,b in f): assert independent
        if independent:
            quotient=prod(q**(3*b-2)*(q*q-1) for q,b in f if q!=p)
            assert quotient%p!=0
        if D==1 and a>=2:
            assert isqrt(d+1)**2!=d+1
            pp+=1
        if d>15 and D>=3 and P>D and independent:
            assert gcd(D,P)==1
            assert (isqrt(d+1)**2==d+1)==(P==D+2)
            dom+=1; ex+=P==D+2; old+=a==1
        if p==3 and a>=2:
            assert ((Q(P,3)+1)*(P+D)<P*D+1)==((2*P-3)*D>P*(P+3)-3)
            pc3+=1
phase=boundary=0
for p in (3,5,7,11):
    inv2=pow(2,-1,p)
    for a,b,c in product(range(p),repeat=3):
        if not any((a,b,c)): continue
        form=lambda r,j: (inv2*c*r*r+a*r*j-inv2*b*j*j)%p
        for r,j in product(range(p),repeat=2):
            assert (form(r+1,j)-form(r,j)-c*r-inv2*c-a*j)%p==0
            assert (form(r,j-1)-form(r,j)-b*j+inv2*b+a*r)%p==0
            phase+=2
        if p==3:
            for beta1,beta2 in product(range(3),repeat=2):
                fibres={}
                for r,j in product(range(3),repeat=2):
                    fibres.setdefault((form(r,j)+beta2*r+beta1*j)%3,[]).append((r,j))
                for S in fibres.values():
                    if len(S)<5: continue
                    if len(S)==6:
                        assert any(len({(u*r+v*j)%3 for r,j in S})<=2 for u,v in product(range(3),repeat=2) if (u,v)!=(0,0))
                    else:
                        assert len(S)==5
                        assert any(sum(k*k for k in Counter((u*r+v*j)%3 for r,j in S).values())!=10
                                   for u,v in product(range(3),repeat=2) if (u,v)!=(0,0))
                    boundary+=1
print(f"{dcount} odd dimensions; {rad} radical-order divisibilities; {pp} pure odd prime powers;")
print(f"{dom} dominant eligible prime-power pairs, including {dom-old} higher-power pairs, {ex} parity boundaries;")
print(f"{pc3} exact three-primary threshold comparisons; {phase} affine finite-difference checks; {boundary} d=9 boundary fibres.")
print("PASS")

