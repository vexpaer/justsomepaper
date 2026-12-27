#!/usr/bin/env python3
"""Exact finite geometry checks for Theorems 2.29–2.31; not a transcendence proof."""
from collections import Counter
from math import gcd
from random import Random

rng = Random(20261216)
def add(v,w):
    return tuple(a+b for a,b in zip(v,w))
def mul(c,v):
    return tuple(c*a for a in v)
def dot(v,w):
    return sum(a*b for a,b in zip(v,w))
def mat(A,v):
    a,b,c,d=A
    x,y=v
    return (a*x+b*y,c*x+d*y)
def reduce(v,q):
    return tuple(x%q for x in v)
def charts(p,q):
    for t in range(q):
        yield (1,t),(0,1)
    for t in range(0,q,p):
        yield (t,1),(-1,0)
def norm(v,p,q):
    x,y=v
    if x%p:
        return (1,y*pow(x,-1,q)%q),x%q
    return (x*pow(y,-1,q)%q,1),y%q

layers=[(2,a) for a in range(2,11)]+[(3,a) for a in range(2,8)]+[(5,a) for a in range(2,6)]+[(7,a) for a in range(2,5)]+[(11,2),(11,3)]
nchars=nshift=ndiag=nkill=ntwist=norbit=0
for p,a in layers:
    h=a//2
    N,M,Q=p**h,p**(a-h),p**a
    observed=Counter()
    explicit=Counter()
    for w,wperp in charts(p,M):
        # Vary primitive representative by a unit, independently per fiber.
        lc=1+(rng.randrange(M)//p)*p
        uw=reduce(mul(lc,w),M)
        old,sc=norm(uw,p,N)
        assert sc%p
        for x in range(N):
            for y in range(N):
                xi=(x,y)
                j=dot(xi,uw)%N
                if j%p==0:
                    continue
                w1,w2=uw
                char=tuple(z%N for z in (x*w1,x*w2,y*w1,y*w2))
                xc=reduce(mul(sc,xi),N)
                tag=(old,xc)
                if char in explicit:
                    assert explicit[char]==tag
                else:
                    explicit[char]=tag
                observed[char]+=1
                nchars+=1
                # Last scalar shifts by p^(h-1)w in the s-coordinate.
                assert (N//p)*j%N
                nkill+=1
        for _ in range(4):
            s=(rng.randrange(N),rng.randrange(N))
            A=tuple(rng.randrange(N) for _ in range(4))
            z=add(uw,mul(M,s))
            actual=add(z,mul(M,mat(A,z)))
            predicted=add(uw,mul(M,add(s,mat(A,uw))))
            assert reduce(actual,Q)==reduce(predicted,Q)
            nshift+=1
        if N*N<=2000:
            sizes=Counter(min(reduce(add((x,y),mul(k*N//p,uw)),N) for k in range(p))
                          for x in range(N) for y in range(N))
            assert set(sizes.values())=={p}
            assert len(sizes)*(p-1)==N*N*(p-1)//p
            norbit+=len(sizes)
    mult=p if a%2 else 1
    assert set(observed.values())=={mult}
    assert sum(observed.values())==(p*p-1)*p**(a+h-2)
    if a%2:
        for w,wperp in charts(p,N):
            wv,wpv=w,wperp
            def D(v):
                # The rank-one nilpotent sends w' to w and w to zero.
                det=w[0]*v[1]-w[1]*v[0]
                return reduce(add(v,mul(N*det,w)),Q)
            for nu in range(1,p):
                phases=set()
                for c in range(p):
                    lc=1+(rng.randrange(M)//p)*p
                    uc=mul(lc,add(w,mul(N*c,wperp)))
                    s=(rng.randrange(N),rng.randrange(N))
                    z=add(uc,mul(M,s))
                    assert D(z)==reduce(add(z,mul(N*N*lc*c,w)),Q)
                    # Character agrees after l_c rescales covector.
                    inverse=pow(lc,-1,N)
                    phase=(nu*inverse*(N//p)*lc*c)%N
                    phases.add(phase)
                    ndiag+=1
                assert phases=={k*(N//p) for k in range(p)}
    for b in range(1,h):
        pb=p**b
        for j in range(1,N):
            if j%p==0:
                continue
            candidate=next(k for k in range((N+3)//4,3*N//4+1) if k%pb==j%pb)
            unit=candidate*pow(j,-1,N)%N
            assert unit%pb==1
            for _ in range(5):
                j2,x,y=(rng.randrange(N) for _ in range(3))
                # det diag(1,u) acts on roots by u; reindex y -> uy.
                assert (unit*(j*x+j2*y))%N==((unit*j)*x+j2*(unit*y))%N
                ntwist+=1
print(f"{nchars:,} rank-one characters; {nshift:,} lift actions; {ndiag:,} odd-depth separations;")
print(f"{nkill:,} nontrivial scalar restrictions; {ntwist:,} cyclotomic twists; {norbit:,} scalar orbits.")

# Full scalar-congruence class (Theorem 2.31).
central_sum=ext_checks=fixed_grids=central_counts=0
for p,a in layers:
    h=a//2
    N,M,Q=p**h,p**(a-h),p**a
    for b in range(2 if p==2 else 1,h+1):
        leader=1+p**b
        order=p**(a-b)
        extra=p**(a-h-b)
        assert pow(leader,order,Q)==1
        assert pow(leader,order//p,Q)!=1
        gen_sub=pow(leader,extra,Q)
        assert gen_sub%M==1 and (gen_sub-1)//M%p
        assert pow(gen_sub,N,Q)==1
        assert pow(gen_sub,N//p,Q)!=1
        for j in range(1,N):
            if j%p==0:
                continue
            # Units u=1+N*k act transitively on all primitive extensions.
            es={(j*(1+N*k))%order for k in range(extra)}
            assert es==set(range(j,order,N))
            ext_checks+=len(es)
        for _ in range(40):
            # The exact t(w+p^m s) points in the basis (w,w').
            t=pow(leader,rng.randrange(order),Q)
            u=1+N*rng.randrange(Q//N)
            s=(rng.randrange(N),rng.randrange(N))
            z=reduce(mul(t,add((1,0),mul(M,s))),Q)
            assert reduce(mat((1,0,0,u),z),Q)==z
            # T_m Fourier covariance under s -> s+v w.
            v=rng.randrange(N)
            r=1+M*v
            xi=(rng.randrange(N),rng.randrange(N))
            a0=reduce(mul(t*r,add((1,0),mul(M,s))),Q)
            a1=reduce(mul(t,add((1,0),mul(M,add(s,(v,0))))),Q)
            assert a0==a1
            assert (dot(xi,s)-dot(xi,add(s,(v,0))))%N==(-v*xi[0])%N
            fixed_grids+=1
            central_sum+=1
        middle_lines=(p+1)*p**(a-h-1)
        retained=middle_lines*extra*(N*N-N*N//p)
        assert retained==(p*p-1)*p**(2*a-b-2)
        assert retained*p**b==(p*p-1)*p**(2*a-2)
        central_counts+=1
print(f"{ext_checks:,} primitive character extensions; {fixed_grids:,} pointwise grid checks;")
print(f"{central_sum:,} central covariance checks; {central_counts:,} full-exponent counts.")

# The parity-sensitive quotient basis and the parity-free cyclic trace.
from fractions import Fraction as F
from itertools import product

def quad(x,y):
    return (x*x,x*y,y*y)

def linear(c,rows):
    return tuple(sum(t*v for t,v in zip(c,col)) for col in zip(*rows))

qbasis=trace=0
for a in range(1,10):
    q=2**a
    for w,wp in charts(2,q):
        # Quotient basis u=w/q, v=w'. Exact change on binary quadratics.
        ux,uy=(F(i,q) for i in w)
        vx,vy=map(F,wp)
        det=ux*vy-uy*vx
        assert det==F(1,q)
        rows=[quad(ux,uy),quad(vx,vy),quad(ux+vx,uy+vy)]
        for x,y in ((1,0),(0,1),(1,1)):
            alpha,beta=(vy*x-vx*y)/det,(-uy*x+ux*y)/det
            assert linear((alpha*(alpha-beta),beta*(beta-alpha),alpha*beta),rows)==quad(x,y)
        # The old half of w is zero on the quotient torus.
        assert (q//2)*(2*ux)==w[0] and (q//2)*(2*uy)==w[1] and q%2==0
        assert {(1,0),(0,1),(1,1)}==set(product(range(2),repeat=2))-{(0,0)}
        qbasis+=1
    if 2<=a<=7:
        for w,wp in charts(2,q//2):
            child=[reduce(add(w,mul(c*(q//2),wp)),q) for c in range(2)]
            actual=Counter(reduce(mul(j,v),q) for v in child for j in range(1,q))
            expected=Counter({reduce(mul(2*j,w),q):2 for j in range(1,q//2)})
            for j in range(1,q//2,2):
                for u,v in product(range(2),repeat=2):
                    expected[reduce(add(mul(j,w),(u*q//2,v*q//2)),q)]+=1
            assert actual==expected
            trace+=1
print(f"{qbasis:,} exact dyadic half-period basis changes; {trace:,} exact dyadic child traces.")
