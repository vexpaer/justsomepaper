#!/usr/bin/env python3
"""Independent integer replay of kernel-order bounds, not a SIC existence test."""
from math import isqrt, gcd

def primes(n):
    sieve=bytearray(b'\x01')*(n+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if sieve[p]: sieve[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def odd_divs(n):
    while n%2==0:n//=2
    ds=[]
    for a in range(1,isqrt(n)+1,2):
        if n%a==0:
            ds.append(a)
            if a*a!=n:ds.append(n//a)
    return sorted(ds)

def factors(n):
    fs=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            fs.append(p)
            while n%p==0:n//=p
    if n>1:fs.append(n)
    return fs

def pass_kernel(D,q,m,s):
    if m==1:return True
    assert (q-s)%m==0 and m%2 and m>1
    M=(q-1)//m+1 if s==1 else (q+1)//m
    return M*(D+q)>D*q+1

def matmul(A,B,p):
    a,b,c,d=A; e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)

def matpow(A,n,p):
    B=(1,0,0,1)
    while n:
        if n%2:B=matmul(B,A,p)
        A=matmul(A,A,p);n//=2
    return B

def primitive(q):
    pf=factors(q-1)
    return next(a for a in range(2,q) if all(pow(a,(q-1)//p,q)!=1 for p in pf))

def torus_gen(q,sign):
    if sign==1:
        a=primitive(q)
        return a,0,0,pow(a,-1,q)
    u=next(i for i in range(2,q) if pow(i,(q-1)//2,q)==q-1)
    fs=factors(q+1)
    for a in range(q):
        for b in range(q):
            if (a*a-u*b*b)%q==1:
                A=(a,b*u%q,b,a)
                if all(matpow(A,(q+1)//p,q)!=(1,0,0,1) for p in fs):
                    return A
    raise RuntimeError(q)

def matrix_replay():
    ts=pcs=0
    for q in primes(251)[1:]:
        for sign in (1,-1):
            G=torus_gen(q,sign)
            for m in odd_divs(q-sign):
                if m==1:continue
                A=matpow(G,(q-sign)//m,q)
                B=(1,0,0,1);ts+=1
                for j in range(1,m+1):
                    B=matmul(B,A,q)
                    if j==m:assert B==(1,0,0,1)
                    else:
                        a,b,c,d=B
                        assert ((a-1)*(d-1)-b*c)%q!=0
                        pcs+=1
                a,b=divmod(q,m)
                shape=[a+1]*b+[a]*(m-b)
                assert sum(shape)==q and m*sum(x*x for x in shape)==q*q+m-1
                assert max(shape)==((q-1)//m+1 if sign==1 else (q+1)//m)
                if sign==1:
                    # Weyl torus lift is multiplication permutation x->A[0]*x.
                    remain=set(range(q));sizes=[]
                    while remain:
                        j0=min(remain);j=j0;n=0
                        while True:
                            remain.remove(j);n+=1;j=A[0]*j%q
                            if j==j0:break
                        sizes.append(n)
                    assert sizes.count(1)==1 and all(x in (1,m) for x in sizes)
                    assert len(sizes)==max(shape)
    print(f"Finite-field cyclic torus checks: {ts} generators, {pcs} nonidentity powers PASS")

def equality_replay(limit):
    eqs=[0,0]
    dimensions=tests=balanced=0
    for q in primes(limit//3)[1:]:
        if q<5:continue
        for D in range(3,min(q-1,limit//q)+1,2):
            if D*q<=15 or q==D+2:continue
            dimensions+=1; balance=q<=2*D-3
            balanced+=int(balance)
            for idx,s in enumerate((1,-1)):
                for m in odd_divs(q-s):
                    if m==1:continue
                    tests+=1
                    M=(q-1)//m+1 if s==1 else (q+1)//m
                    lhs=M*(D+q);rhs=D*q+1
                    assert (lhs>rhs)==pass_kernel(D,q,m,s)
                    if balance:assert lhs<=rhs
                    if s==1:
                        assert (lhs-rhs)*m==(q-1)*(D+q-m*(D-1))
                    else:assert (lhs-rhs)*m==(q+1)*(D+q)-m*rhs
                    if lhs==rhs:
                        eqs[idx]+=1
                        if s==1:
                            assert q==(m-1)*D-m
                            assert M*m==(m-1)*D-1
                            assert (m-1)**2*(D*q+1)-M*M*m*m==(m-2)*q*((m-1)*D-1)>0
                        else:
                            assert m==D and q==D*D-D-1 and M==D-1
                            assert (m*m)%(m+1)!=0
    print(f"General Dq <= {limit}: {dimensions} splits, {tests} torus orders, {balanced} balanced; split/nonsplit equality candidates eliminated {eqs} PASS")

def semiprime_census(limit):
    pairs=0; n_all=n_new=assign_all=assign_old=assign_new=0
    reduced_n_dims=reduced_max_dims=0
    forced_inj=0; coupled_mixed=0; composite_extra=0;strict_extra=0
    examples=[]
    ps=primes(limit//3)
    for i,p in enumerate(ps):
        if p==2:continue
        allowed=sorted(set([1,p]+odd_divs(p-1)+odd_divs(p+1)))
        for q in ps[i+1:]:
            if p*q>limit:break
            if p*q<=15 or q==p+2:continue
            pairs+=1
            n0={1};n1={1};h0={(1,1)};h1={(1,1)};h_old={(1,1)}
            for sign in (1,-1):
                for n in odd_divs(q-sign):
                    if n==1:continue
                    n0.add(n)
                    for h in allowed:
                        if n%h:continue
                        m=n//h;h0.add((n,h))
                        # Old draft's odd-prime restriction (including p by identity-factor vanishing).
                        old=all(q>=(l-1)*p-l for l in factors(m))
                        if old:h_old.add((n,h))
                        ok=pass_kernel(p,q,m,sign)
                        if ok:
                            n1.add(n); h1.add((n,h))
                            if p%n==0 and n>1 and q<p*p-2*p:assert h==p
                            if p<=q and n%p==0 and q<p*p-2*p:assert h==p
                        elif old:
                            if len(factors(m))>1 or any(m%(l*l)==0 for l in factors(m)):
                                composite_extra+=1
                            if ((q-1)//m+1 if sign==1 else (q+1)//m)*(p+q)==p*q+1:
                                strict_extra+=1
            assert h1<=h_old<=h0
            n_all+=len(n0);n_new+=len(n1)
            assign_all+=len(h0);assign_old+=len(h_old);assign_new+=len(h1)
            if len(n1)<len(n0):
                reduced_n_dims+=1
                if len(examples)<12:examples.append((p,q,max(n0),max(n1),len(n0),len(n1)))
            if max(n1)<max(n0):reduced_max_dims+=1
            if all(n==h for n,h in h1):forced_inj+=1
            if q%p in (1,p-1) and q<p*p-2*p:coupled_mixed+=1
    print(f"Semiprimes d <= {limit}: {pairs} non-twin pairs, baseline {n_all} dimension-order and {assign_all} dimension-(n,h) candidates.")
    print(f"Odd-prime-only filter leaves {assign_old}; strict full-kernel leaves {n_new} dimension-order and {assign_new} (n,h) candidates; {reduced_n_dims} dimensions lose orders, {reduced_max_dims} lower max order.")
    print(f"Both projections necessarily injective in {forced_inj} dimensions by candidate sieve; {coupled_mixed} automatically mixed coupled dimensions; {composite_extra} composite/power assignments excluded beyond prime-only and {strict_extra} strict-equality assignment exclusions (counts may overlap).")
    print("Examples (p,q,old max,new max,old count,new count):", examples)
if __name__=='__main__':
    matrix_replay()
    equality_replay(20000)
    semiprime_census(20000)
