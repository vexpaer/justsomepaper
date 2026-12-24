"""Exact quantitative bounds for the odd part of OEIS A382837.

No external dependencies. The asymptotic moment argument is in ODD_DENSITY.md.
The script verifies its numerical inequalities, not a Lean formalization.
"""
from fractions import Fraction as F
from math import lcm, prod, isqrt, comb
from bisect import bisect_right

B=58
R=100000
K=16
L=lcm(*range(1,B+1))
D=lcm(*range(1,B+2))
C=10**48                 # outward rounding for prime-power sums
Q=10**36                 # outward rounding of class probabilities
N0=59962058822313070431766304096730645990525
LOW_G=570310273350825782775
UPPER_WEIGHT=1332655540563858981827316709504803350720
LOW_DEN=11829275587071136809766737402022080070910971076523718564825275

def phi(x,ps):
    ds=[p for p in ps if x%p==0]
    return x*prod(p-1 for p in ds)//prod(ds)

def ceil_ratio(a,b):
    return (a+b-1)//b

def main():
    sieve=bytearray(b'\1')*(R+1)
    sieve[:2]=b'\0\0'
    for p in range(2,isqrt(R)+1):
        if sieve[p]:
            sieve[p*p:R+1:p]=b'\0'*((R-p*p)//p+1)
    primes=[p for p in range(2,R+1) if sieve[p]]
    small=[p for p in primes if p<=B]
    # Separate trial-division check for all primes relevant to the lower
    # bound and the initial primality products.
    assert [p for p in primes if p<=1000]==[p for p in range(2,1001)
        if all(p%d for d in range(2,isqrt(p)+1))]
    m=[None]+[F(sum(ceil_ratio(C,p**(j+1)) for p in primes if p>B)
             +ceil_ratio(C,j*R**j),C) for j in range(1,K+1)]
    # Bell partition recursion, with all terms nonnegative.
    bell=[F(1)]
    for k in range(1,K+1):
        bell.append(sum(comb(k-1,j-1)*m[j]*bell[k-j] for j in range(1,k+1)))
    # Independent series multiplication (exp(sum m_j z^j/j!)).
    from math import factorial
    ser=[F(1)]+[F(0)]*K
    for j in range(1,K+1):
        q=m[j]/factorial(j)
        new=[F(0)]*(K+1)
        for i in range(K+1):
            for e in range((K-i)//j+1):
                new[i+j*e]+=ser[i]*q**e/factorial(e)
        ser=new
    assert all(ser[k]*factorial(k)==bell[k] for k in range(K+1))
    # Prime support products; stop at the first one exceeding N0.
    P=[1];rho=[F(1)]
    for p in primes:
        if p<=B:continue
        P.append(P[-1]*p);rho.append(rho[-1]*F(p-1,p))
        if P[-1]>=N0:break
    assert P[-1]>=N0
    # Independently enumerate odd divisors from prime powers, with class
    # weights from phi(L/g), and use paired sums instead of sign-state.
    gs=[1]
    for p in small[1:]:
        powers=[1]
        while L%(powers[-1]*p)==0:powers.append(powers[-1]*p)
        gs=[g*v for g in gs for v in powers]
    assert len(gs)==147456 and len(set(gs))==len(gs)
    total=0;W=0;min_possible=None
    for g in gs:
        w=phi(L//g,small);total+=w
        t=F(phi(g,small),g)
        divs=[v for v in range(3,B+1,2) if g%v==0]
        S=sum(D//x-D//y for x,y in zip(divs[::2],divs[1::2]))
        if len(divs)%2:S+=D//divs[-1]
        U=F(S+(D//(B+1) if len(divs)%2==0 else 0),D)
        if g>1:U=min(U,F(1,next(p for p in small if g%p==0)))
        delta=1-U/t
        assert delta>0
        # Verify the exclusion directly: any n < N0 in this class has
        # at most k outside primes, and its phi ratio is >= t*rho[k].
        if g<N0:
            k=bisect_right(P,(N0-1)//g)-1
            assert t*rho[k]>=U,(g,k,t*rho[k],U)
        # The largest class probability bound among finite integers is
        # controlled asymptotically by Bell[K]/delta**K.
        prob=bell[K]/delta**K
        W+=w*min(Q,ceil_ratio(prob.numerator*Q,prob.denominator))
    assert total==L//2
    assert W==UPPER_WEIGHT
    assert W*10**22 < 82*Q*L  # < 8.2e-21
    # Exact lower certificate for a specific periodic family, not a
    # numerical search for or assertion of the first odd member.
    g=LOW_G
    assert g%2==1 and L%g==0
    outside=[p for p in primes if B<p<=151]
    H=prod(outside)
    divs=[v for v in range(3,B+1,2) if g%v==0]
    S=sum((F((-1)**i,v) for i,v in enumerate(divs)),F(0))
    if len(divs)%2:S-=F(1,B+1)
    tot=F(phi(g,small),g)*prod(F(p-1,p) for p in outside)
    assert S>tot
    assert phi(L//g,small)==96
    assert F(phi(L//g,small),L*H)==F(1,LOW_DEN)
    print("PASS odd classes",len(gs),"total weight",total)
    print("No odd members below",N0)
    print("Odd upper density <=",F(W,Q*L),"< 8.2e-21")
    print("Odd lower density >=",F(1,LOW_DEN),"; witness g",g,"H",H)
    print("Witness lower reciprocal prefix",S,"totient upper",tot)

if __name__=="__main__":
    main()
