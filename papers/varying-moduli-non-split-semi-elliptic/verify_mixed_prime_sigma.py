#!/usr/bin/env python3
"""Exact CRT/Ramanujan, fiber-basis and numerical mixed isogeny checks."""
import cmath
import math
from fractions import Fraction
from itertools import product
from functools import lru_cache
from collections import namedtuple

def prime(n):
    return n>1 and all(n%j for j in range(2,math.isqrt(n)+1))

@lru_cache(None)
def split_prime(N, ps):
    P=next(P for i in range(1,10000) if prime(P:=i*N+1))
    root=next(z for x in range(2,P) if (z:=pow(x,(P-1)//N,P)) and
              all(pow(z,N//p,P)!=1 for p in ps))
    return P,root

def check_fourier():
    tests=0
    for ps in ((2,3),(2,5),(3,5),(2,3,5),(2,3,5,7),(3,5,7)):
        for hs in product(range(1,4 if len(ps)==2 else 3),repeat=len(ps)):
            Ns=[p**h for p,h in zip(ps,hs)]
            N=math.prod(Ns)
            if N>2500:continue
            P,z=split_prime(N,ps)
            target=math.prod((1-pow(p,-2,P))%P for p in ps)%P
            order=[N//math.gcd(s,N) for s in range(N)]
            coeff={d:pow(d,-2,P) for d in set(order)}
            zpow=[pow(z,s,P) for s in range(N)]
            seen={tuple(s%n for n in Ns) for s in range(N)}
            assert len(seen)==N and target
            # A range of primitive frequencies, including −1.
            for j in sorted({1,N-1}|{j for j in range(2,min(N,31)) if math.gcd(j,N)==1}):
                value=sum(zpow[(j*s)%N]*coeff[d] for s,d in enumerate(order))%P
                assert value==target,(ps,hs,j)
                tests+=1
            Qs=[p**(2*h+((h+u)%2)) for u,(p,h) in enumerate(zip(ps,hs))]
            Q=math.prod(Qs); assert N*N<=Q
            local={tuple(((Q//N)*s)%q for q in Qs) for s in range(N)}
            assert len(local)==N
            for u,q,n in zip(range(len(Ns)),Qs,Ns):
                assert {c[u] for c in local}==set(range(0,q,q//n))
    return tests

def det(A):
    A=[[Fraction(c) for c in r] for r in A]; d=Fraction(1)
    for i in range(len(A)):
        j=next(j for j in range(i,len(A)) if A[j][i])
        if j!=i:A[i],A[j]=A[j],A[i];d=-d
        u=A[i][i];d*=u
        for j in range(i+1,len(A)):
            h=A[j][i]/u
            for k in range(i+1,len(A)):
                A[j][k]-=h*A[i][k]
    return d

def check_projection():
    checks=0
    for a,b in ((2,3),(2,5),(3,5),(3,7),(5,7)):
        for ia,ib in product(range(a),range(b)):
            pairs=list(product([i for i in range(a) if i!=ia],
                               [j for j in range(b) if j!=ib]))
            A=[[(a*int(i==k)-1)*(b*int(j==l)-1) for k,l in pairs] for i,j in pairs]
            assert det(A)==a**((a-2)*(b-1))*b**((b-2)*(a-1))
            checks+=1
    return checks

@lru_cache(None)
def wp(x,y,tau):
    x=x-round(x);y=y-round(y); z=x+y*tau
    q=cmath.exp(2j*math.pi*tau)
    ans=math.pi**2/cmath.sin(math.pi*z)**2-math.pi**2/3
    for n in range(1,32):
        ans+=8*math.pi**2*n*q**n/(1-q**n)*(1-cmath.cos(2*math.pi*n*z))
    return ans

def kernel(a,b,Q,tau):
    return sum(wp(Fraction(a*j,Q)%1,Fraction(b*j,Q)%1,tau) for j in range(1,Q))

def check_isogeny():
    tests=0; worst=0
    for p,m in ((2,3),(3,4),(2,9),(3,5),(2,15)):
        for tau in (complex(0,1.1),complex(.19,1.4)):
            for a in (1,2):
                for d in range(m):
                    if math.gcd(d,m)>1 and d:continue
                    Q=p**(a+1)*m
                    # Parent generator has local slope u mod p^a, and d mod m.
                    for u in (0,1,p**a-1):
                        parent=p**a*m
                        b=next(z for z in range(parent) if z%(p**a)==u and z%m==d)
                        js=[z for z in range(Q) if z%parent==b]
                        curr=kernel(1,b,parent,tau)
                        prev=kernel(1,b,parent//p,tau)
                        value=sum(kernel(1,z,Q,tau) for z in js)
                        wanted=p*(p+1)*curr-p*p*prev
                        err=abs(value-wanted)/max(1.,abs(value),abs(wanted))
                        assert err<1e-9,(p,m,a,u,d,err)
                        worst=max(worst,err);tests+=1
    return tests,worst

if __name__=='__main__':
    print('Exact finite-field Fourier frequencies with CRT fibers:',check_fourier())
    print('Exact tensor child projection determinants:',check_projection())
    print('Independent complex child trace checks and relative error:',check_isogeny())
