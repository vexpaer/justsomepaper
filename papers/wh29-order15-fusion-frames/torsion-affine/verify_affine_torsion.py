from fractions import Fraction as F
from itertools import product
from math import gcd,isqrt
def prime(p):return p>=2 and all(p%j for j in range(2,isqrt(p)+1))
# Exact tau_d exponent mod 2d: tau = exp(pi i*(d+1)/d).
count=0; rankchecks=0; local=0
for d in range(2,121):
    for p in range(2,d+1):
        if d%p or not prime(p):continue
        q=d//p
        c=1
        powr=1 if p==2 else 2
        for j in range(d):
            assert ((d+1)*powr*c*q*((j+p)**2-j*j))%(2*d)==0
        for b in range(d):
            if (powr*b*p)%d:continue
            assert powr*b%q==0
            if p==2:
                assert ((d+1)*c*q+2*b)%(2*d) not in (0,d)
            else:
                k=2*b//q
                center=(-k*pow(2*c,-1,p))%p
                for j in range(p):
                    assert (c*(j+center)**2+k*(j+center)-(c*center**2+k*center)-c*j*j)%p==0
            count+=1
        for r in range(1,d):
            C=F(r*(d-r),d*d-1)
            assert 0<C<1
            if p>2:
                s=min(r%p,p-r%p)
                if s and abs(d-2*r)>=2:assert F(s*(p-2*s),2)>(p-1)*C
                if not s:assert (p-1)*C<p
                if abs(d-2*r)==1:assert (p-1)*C==F(p-1,4)
            rankchecks+=1
    for m in range(2,d):
        if d%m or gcd(m,d//m)!=1:continue
        assert F(m*m-1,d+1)<m-1
        if m==2:assert all(3*F(r*(d-r),d*d-1)<1 for r in range(1,d))
        local+=1
# Independent brute integer minima for several primes and all residues.
for p in (3,5,7):
    h=(p-1)//2
    for s in range(p):
        lo=min(p*bs[0]**2+F(p,2)*sum(b*b for b in bs[1:])-s*s for bs in product(range(-2,4),repeat=h+1) if sum(bs)==s)
        t=min(s,p-s);assert lo==F(t*(p-2*t),2)
print('PASS affine phase cases', count, 'rank cases',rankchecks,'local factorizations',local)
