from fractions import Fraction as F
from math import lcm, prod, isqrt

def independent(B):
    L=lcm(*range(1,B+1))
    primes=[]; tmp=L
    for p in range(2,B+1):
        if tmp%p==0:
            e=0
            while tmp%p==0: tmp//=p; e+=1
            primes.append((p,e))
    assert tmp==1
    # Enumerate the actual gcd classes g | L. Weight phi(L/g).
    # Instead of using a primality test, trial-divide L.
    gcds=[1]
    for p,e in primes: gcds=[g*p**v for g in gcds for v in range(e+1)]
    def phi(n):
        return n*prod(p-1 for p,_ in primes if n%p==0)//prod(p for p,_ in primes if n%p==0)
    D=lcm(*range(1,B+2)); numer=0; allweights=0
    for g in gcds:
        w=phi(L//g); allweights+=w
        ds=[d for d in range(2,B+1) if g%d==0]
        # Pad odd list with fictitious final cofactor B+1.
        if len(ds)%2: ds.append(B+1)
        a=sum(D//d-D//e for d,e in zip(ds[::2],ds[1::2]))
        if a*g>D*phi(g): numer+=w
    assert allweights==L
    return F(numer,L)
if __name__=='__main__':
    assert independent(15)==F(1069,30030)
    assert independent(47)==F(78762675406187219,1317620962689624450)
    assert independent(53)==F(920935350625927485,15208273956022020874)
    print('Independent gcd-class enumeration PASS B=15,47,53')
