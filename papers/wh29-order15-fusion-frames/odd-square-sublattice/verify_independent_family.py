"""Exact integer replay of the broadened sublattice obstruction and rank branches."""
from math import isqrt
n=0
for q in range(3,1002,2):
    Q=q*q; B=Q-2
    ds={d for j in range(1,isqrt(Q)+1) if Q%j==0 for d in (j,Q//j)}
    for l in ds:
        if l%4!=3: continue
        r=(Q//l-1)//2
        N=(B*B-1)//2
        S=((B-1)*(l*r-(B+1)//2))//2
        assert l*(B-1)*r==N+2*S
        assert S==-(B-1)*(l-1)//4
        assert N*((l-1)//2)%2==0 and S%2==1
        n+=1
print(n,"odd divisor parity checks PASS")
for p,cap in [(3,1),(5,3)]:
    rank=(196+p+195//p-1)//(p+195//p)
    assert rank>cap
    print(p,rank,cap)
