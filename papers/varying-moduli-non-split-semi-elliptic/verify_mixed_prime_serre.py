"""Finite replay of CRT phase, signed counts and translated zeta profile.

These checks illustrate the proof; floating profiles do not establish the
uniform depth cut-off. No external data or packages are required.
"""
from cmath import exp, pi
from itertools import combinations, product
from math import gcd, prod, tan
from functools import lru_cache

M = 2521
assert all(M % d for d in range(2, 51))
@lru_cache(None)
def primroot(p):
    return next(g for g in range(2, p) if len({pow(g,k,p) for k in range(p-1)}) == p-1)
G = primroot(M)

@lru_cache(None)
def units(n):
    return tuple(i for i in range(1,n) if gcd(i,n)==1) if n>1 else (0,)

def phi(n): return len(units(n))

def sets(P):
    for size in range(len(P)+1):
        yield from combinations(P, size)

def saw(n,h):
    return (2*h-n)*pow(2*n,-1,M)%M if h else 0

def chi_mod(P, powers, x):
    out=1
    for p,k in zip(P,powers):
        if not k:continue
        if x%p==0:return 0
        a=next(j for j in range(p-1) if pow(primroot(p),j,p)==x%p)
        out=out*pow(G, a*k*((M-1)//(p-1)), M)%M
    return out

def test_exact():
    outputs=0
    for P in [(2,3),(3,5),(2,5,7),(3,5,7),(2,3,5,7),(3,7,11,13)]:
        for powers in product(*(range(p-1) for p in P)):
            if sum(powers)%2!=1:continue
            F=tuple(p for p,k in zip(P,powers) if k)
            f=prod(F)
            if f>1500:continue
            z=lambda x:chi_mod(P,powers,x)
            sf=sum(z(h)*saw(f,h) for h in units(f))%M
            kf=sum(f//p for p in F)%f
            alt=0
            for S in sets(P):
                if not S:continue
                D=prod(S)
                if D>1500:continue
                kD=sum(D//p for p in S)%D
                if not set(F).issubset(S): continue # exact projection vanishes
                left=sum(z(h)*saw(D,(h*kD)%D) for h in units(D))%M
                B=tuple(p for p in S if p not in F)
                right=sf*pow(z(kf),-1,M)*prod((pow(z(p),-1,M)-1)%M for p in B)%M
                assert left==right
                alt+=(-1)**len(S)*left*pow(phi(D),-1,M)
                outputs+=1
            if prod(P)<=1500:
                expected=(-1)**len(F)*sf*pow(z(kf)*phi(f),-1,M)
                expected*=prod((p-pow(z(p),-1,M))*pow(p-1,-1,M) for p in P if p not in F)
                assert (alt-expected)%M==0
    return outputs

def check_counts():
    for p in (2,3,5,7):
        for a in (3,4):
            q=p**a
            U=q*q-(q//p)**2
            Up=(q//p)**2-(q//(p*p))**2
            assert U-Up==(p*p-1)**2*p**(2*a-4)
            assert U%2==Up%2==0
    return 8

def beta(x,y,tau):
    y=y%1
    z=exp(2j*pi*(x+y*tau))
    Q=exp(2j*pi*tau)
    if y==0:
        return pi/tan(pi*x)+4*pi*sum(Q**j/(1-Q**j)*
          ((exp(2j*pi*j*x)-exp(-2j*pi*j*x))/(2j)) for j in range(1,50))
    return -2j*pi*(.5-y+sum((z**j-(Q/z)**j)/(1-Q**j) for j in range(1,190)))

def check_numeric():
    N=0
    for P, depths in [((2,3),(3,2)),((3,5),(2,2)),((2,3,5),(2,2,2))]:
        q=prod(p**a for p,a in zip(P,depths))
        for p0 in P:
            if p0==2:continue
            g=primroot(p0)
            logs={pow(g,j,p0):j for j in range(p0-1)}
            for chi_power in (1,):
                z=lambda x:exp(2j*pi*chi_power*logs[x%p0]/(p0-1))
                for tau in (1.1j,.23+1.37j):
                    H=sum(z(r)*beta(r/q,0,tau) for r in units(q))
                    S=sum((-1)**len(A)*sum(z(r)*beta(r/q,
                        (sum(r*(q//p) for p in A)%q)/q,tau)
                        for r in units(q)) for A in sets(P))
                    assert abs(H)>1 and abs(S)>1
                    # Quantitative with these moderate profiles; phases matter.
                    assert abs(S-H)<(1/(p0**.5)+.03)*abs(H),(P,p0,abs(S-H)/abs(H))
                    N+=1
    for P, q, characters in [((3,5),225,((3,2,2,1),(5,2,4,2))),
                              ((3,5),225,((9,2,6,1),)),
                              ((2,3),144,((4,3,2,1),(3,2,2,0)))]:
        from math import lcm
        L=lcm(*(x[0] for x in characters if x[3]))
        dictionaries=[({pow(g,j,n):j for j in range(o)},o,k) for n,g,o,k in characters]
        def z(x):
            return prod(exp(2j*pi*k*lookup[x%n]/o)
                        for (n,_,_,_),(lookup,o,k) in zip(characters,dictionaries))
        for tau in (1.24j,.16+1.41j):
            H=sum(z(r)*beta(r/q,0,tau) for r in units(q))
            C=sum((-1)**len(A)*sum(z(r)*beta(r/q,
                 (sum(r*(q//p) for p in A)%q)/q,tau)
                 for r in units(q)) for A in sets(P) if A)
            squarefree=all(L%(p*p) for p in P)
            target=1/(L**.5) if squarefree else 0
            assert abs(abs(C)/abs(H)-target)<.06,(P,L,abs(C)/abs(H),target)
            N+=1
    return N

if __name__=="__main__":
    print("exact CRT sawtooth and phase factors:",test_exact())
    print("exact signed child counts:",check_counts())
    print("direct translated zeta profiles:",check_numeric())
