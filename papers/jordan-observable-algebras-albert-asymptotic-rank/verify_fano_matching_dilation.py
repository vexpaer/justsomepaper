#!/usr/bin/env python3
"""Exact Q(sqrt(2)) checks for Fano matching-edge dilation and apex weight."""
from fractions import Fraction as R

# Reuse the quadratic arithmetic of the exact threshold replay.
from verify_fano_matching_motion import Q, shifts

zero, one, root = Q(), Q(1), Q(0, 1)
d0 = root*R(1,3)


def div(a,b):
    a,b=Q(a),Q(b)
    norm=b.a*b.a-2*b.b*b.b
    assert norm
    return a*Q(b.a/norm,-b.b/norm)


def sqrt_pair(t):
    """Rational unit vector with nonnegative coordinates."""
    return 2*t/(1+t*t), (1-t*t)/(1+t*t)


def verify(a,b,U,m,n,u,v,T):
    M=(1+3*a*b)/2
    F=1-M-3*b*b/2
    T0=R(1,3)*(M+2*F)
    assert T >= d0 and Q(T0) >= T
    lam=div(U-T,U-T0)
    assert lam>=1
    Mp=lam*M-(lam-1)*U
    Fp=lam*F-(lam-1)*U
    assert Mp+2*Fp==3*T==3*(m*n)+root*(u*v)
    Hm=div(Mp-m*n,u*v)
    Hf=div(Fp-m*n,u*v)
    assert Hm>=d0 and Q(0,R(1,2))>=Hm
    assert Hm+2*Hf==root
    x=(root*Hm-1)*R(1,2)
    y=-R(1,2)-2*x
    A=[one,x,y,x,x,y,x]
    C=[sum(A[(j-k)%7] for k in shifts)*Q(0,R(1,2)) for j in range(7)]
    assert sum(A)==0 and sum(C)==0
    # A is a Laplacian; the centered cross block is its polar transport.
    assert all(zero>=s for s in A[1:])
    for j in range(7):
        cp=m*n+u*v*C[j]
        need=M if j==0 else F if j in (1,3) else -1+3*b*b/2 if j in (4,6) else -1
        assert cp>=lam*need-(lam-1)*U
        if j in (0,1,3):
            assert cp==lam*need-(lam-1)*U
        pa=m*m+u*u*A[j];la=n*n+v*v*A[j]
        intra=1 if j==0 else -R(1,2)-3*a*b/2 if j in (2,5) else -R(1,2)
        assert pa>=intra and la>=intra


no_atom=equal=unequal=0
for i in range(990,1001):
    beta=R(i,500)
    denom=1-beta+beta*beta
    a,b=(beta*beta-1)/denom,beta*(2-beta)/denom
    assert a*a+a*b+b*b==1
    T0=R(1,2)-b*b-a*b/2
    for ratio in [R(1),R(3,2),R(2),R(5),R(11)]:
        U=(ratio*ratio+1)/(2*ratio)
        verify(a,b,U,R(0),R(0),R(1),R(1),d0)
        no_atom+=1
        for j in range(1,28):
            m,u=sqrt_pair(R(j,200))
            for k in range(j,28):
                n,v=sqrt_pair(R(k,200))
                T=Q(m*n)+d0*(u*v)
                if not (T>=d0 and Q(T0)>=T):
                    continue
                h2=div(T*T-d0*d0,1-d0*d0)
                if not (Q(m*m)>=h2 and Q(n*n)>=h2 and h2>=T*T*max(m*m,n*n)):
                    continue
                Am=Q(m*m)+d0*d0*(1-m*m)
                if not (T*m>=Am*n):
                    continue
                assert (T*m-Am*n)*(T*m-Am*n)==d0*d0*(1-m*m)*(Am-T*T)
                verify(a,b,U,m,n,u,v,T)
                if m==n:
                    assert div(T-d0,1-d0)==m*m
                    equal+=1
                else:
                    unequal+=1
assert min(no_atom,equal,unequal)>0
print(f"PASS {no_atom} zero-atom, {equal} equal-mean, {unequal} unequal-mean exact profiles")
