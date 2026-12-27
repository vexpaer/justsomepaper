from itertools import product
from fractions import Fraction
from collections import Counter
count=0
for p in [5,7,11,13,17,19,23,29,31]:
    ns=next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
    for c,d in product(range(p),repeat=2):
        vals=Counter(((x*x+ns*y*y+c*x-ns*d*y)%p,(2*x*y+d*x-c*y)%p) for x,y in product(range(p),repeat=2))
        target=(p*p+1)//2 if (c,d)==(0,0) else (5*p*p+3)//8
        assert len(vals)==target
        if (c,d)!=(0,0):
            assert sum(v*(v-1) for v in vals.values())==p*p-1
            assert max(vals.values())<=4
        count+=p*p
    print("external pencil exact all c",p,p*p,"maps")
print("field evaluations",count)
for p in [5,7]:
    S=(5*p*p+3)//8
    for a,b in [(1,1),(1,-1),(-1,-1)]:
        q=2*p+a; r=(4*p+b if a==b else 2*p+b)
        m=[(q-a)//p+a]+[(q-a)//p]*(p-1)
        n=[(r-b)//p+b]+[(r-b)//p]*(p-1)
        vals=sorted((x*y for x in m for y in n),reverse=True)
        z=sum(vals[:S]); z2=sum(vals[:(p+1)**2//4])
        assert 4*z<3*q*r and 2*z2<q*r
        print('top mass',p,a,b,S,z,z2,q*r)
for p in range(11,5000,2):
    assert Fraction(5,8)+Fraction(3,8*p*p)+Fraction(1,p)<Fraction(3,4)
    assert Fraction((p+1)**2,4*p*p)+Fraction(1,p)<Fraction(1,2)
for p in range(5,5000,2):
    assert Fraction(27*(p*p+1),2*(2*p+1)**3)<=Fraction(351,1331)
# Test the simultaneous-centering coefficient constraint over all p^6 linear maps
# on binary quadratic forms for a few p. Rank-one tests on x^2, y^2
# first force two coefficients to vanish.
for p in [5,7,11,13]:
    total=0
    for a,b,c,d in product(range(p),repeat=4):
        ok=all((2*t*d+t*t*b-t*(a+2*t*c))%p==0 for t in range(p))
        assert ok==((2*d-a)%p==0 and (2*c-b)%p==0)
        total+=1
    print("centering tests",p,total)
print('PASS')

