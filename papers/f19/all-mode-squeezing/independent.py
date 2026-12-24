"""Independent exact angular Fourier formula via coefficient expansion.
Alternative radial/squeeze mesh on selected boundary sizes.
The core certificate is a rigorous lower bound, not sampled states."""
from math import factorial, comb
from fractions import Fraction as F
import json
import certificate as c
# Algebraic identity for every l,k in each tested degree:
# the contribution with n-2k polynomial degree and l-k backwards factors
# equals the Laguerre series coefficient after b=-t/(2a).
tests=0
for n in range(1,41):
    for l in range(n//2+1):
        for k in range(l+1):
            j=l-k
            direct=F(factorial(n),2**k*factorial(k)*factorial(n-2*k))*comb(n-2*k,j)*F((-1)**j,2**j)
            lag=F(factorial(n),factorial(n-l)*2**l)*F((-1)**j*comb(n-l,l-j),factorial(j))
            assert direct==lag
            tests+=1
print("PASS exact Fourier coefficient identities",tests)
# Recompute selected sizes on different independently chosen partitions.
c.D=80;c.C=800
roots=json.load(open('roots.json'))
for n in [8,12,20,30,40]:
    row=c.run(n,roots[str(n)])
    assert row[-1]
    print("alternate grid",row)
print("PASS")
