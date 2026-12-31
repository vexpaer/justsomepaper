"""Exact independent integer-weight sign laws, zeta transform and moments."""
from fractions import Fraction
from verify_marginal_ranks import law_labels
from math import comb

checks=0
for n in range(1,11):
    for M,u in law_labels(n):
        # Independent expansion: each Q edge contributes (++,2) or (--,1);
        # the singleton contributes either sign once.
        weights={0:1}
        for a,b in M:
            bit=(1<<a)|(1<<b)
            weights={s|v:q*k for s,q in weights.items() for v,k in [(0,2),(bit,1)]}
        if u is not None:
            weights={s|v:q for s,q in weights.items() for v in [0,1<<u]}
        den=3**len(M)*(1 if u is None else 2)
        counts=[weights.get(s,0) for s in range(1<<n)]
        for i in range(n):
            for s in range(1<<n):
                if not s&(1<<i):
                    counts[s]+=counts[s|(1<<i)]
        assert counts[0]==den
        for s,c in enumerate(counts):
            e=sum(bool(s&(1<<a)) and bool(s&(1<<b)) for a,b in M)
            z=int(u is not None and bool(s&(1<<u)))
            t=s.bit_count()
            assert c*3**(t-e-z)*2**z==den
            checks+=1
    print(n,checks)
print("PASS",checks,"exact integer moment identities")
