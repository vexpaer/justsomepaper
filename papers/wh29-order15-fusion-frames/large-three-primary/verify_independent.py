from itertools import product
from math import gcd
def mul(A,B,p):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def det(A,p): return (A[0]*A[3]-A[1]*A[2])%p
I=(1,0,0,1)
checks=0; pairs=0
for U in product(range(3),repeat=4):
    if det(U,3)!=1 or U==I or mul(mul(U,U,3),U,3)!=I: continue
    for M in product(range(3),repeat=4):
        if M==(0,0,0,0) or (M[0]+M[3])%3: continue
        if mul(U,M,3)==mul(M,U,3):
            assert det(M,3)==0; pairs+=1
assert pairs==16
for M in range(2,1001):
    if M%3==0: continue
    for t in (9,27,81,243,729,2187):
        if t*(2*M-1)<=M*M+M-1: continue
        assert 2*t>M
        for A in range(2,M+1):
            if M%A: continue
            C=M//A
            # mixed case
            assert (A+1)*(A+t*C)<3*t*M+1
            checks+=1
            # Type I: active support omits a prime-power factor >=5
            if C>=5 and A<=M//5:
                assert 3*A*A+3*A+t*C<2*t*M+1
                checks+=1
            if A==2:
                assert 2+3*t*C<3*t*M+1
            else:
                assert (A+2)*(A+3*t*C)<3*(3*t*M+1)
            checks+=1
print("PASS",pairs,"rank-one centralizer pairs;",checks,"integer threshold and kernel bounds")
