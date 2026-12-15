
import math
from fractions import Fraction
from mpmath import mp
mp.dps=78

def B_real(x,tau):
    Q=mp.exp(2*mp.pi*1j*tau)
    return mp.pi*mp.cot(mp.pi*x)+4*mp.pi*mp.nsum(lambda n: Q**n*mp.sin(2*mp.pi*n*x)/(1-Q**n),[1,mp.inf])

def sigma_and_zeta(z,tau,Omega):
    q=mp.exp(mp.pi*1j*tau)
    Q=q*q
    a=mp.pi**2/3*(1-24*mp.nsum(lambda m:m*Q**m/(1-Q**m),[1,mp.inf]))
    x=z/Omega
    h=mp.jtheta(1,mp.pi*x,q)
    sig=(Omega/mp.pi)*mp.exp(a*x*x/2)*h/mp.jtheta(1,0,q,1)
    zet=(a*x+mp.pi*mp.jtheta(1,mp.pi*x,q,1)/h)/Omega
    return sig,zet,a/Omega

def wp(z,tau,Omega):
    q=mp.exp(mp.pi*1j*tau)
    x=mp.pi*z/Omega
    t,t1,t2=[mp.jtheta(1,x,q,k) for k in (0,1,2)]
    _,_,eta=sigma_and_zeta(z,tau,Omega)
    return -eta/Omega-(mp.pi/Omega)**2*(t2/t-(t1/t)**2)

def ae(a,b,eps='1e-62'):
    return abs(a-b)<mp.mpf(eps)*max(1,abs(a),abs(b))

# Independent algebraic 3-division polynomial on y^2=4x^3-4x.
Omega=mp.sqrt(2)*mp.ellipk(mp.mpf('0.5'))
tau=1j
z=Omega/3
x=wp(z,tau,Omega)
y=mp.diff(lambda zz:wp(zz,tau,Omega),z)
assert ae(x,mp.sqrt(1+2*mp.sqrt(3)/3))
assert ae(y*y,4*x**3-4*x)
psi=lambda x:3*x**4-6*x*x-1
d1=(12*x**3-12*x)*y
d2=(36*x*x-12)*y*y+(12*x**3-12*x)*(6*x*x-2)
assert ae(psi(x),0)
assert ae(-d2/(18*d1),B_real(mp.mpf(1)/3,tau)/Omega)

# Distribution on three inequivalent lattices, two odd primes, several lattice enlargements.
distribution=0
for tau in [mp.j,mp.mpf('0.23')+mp.j*mp.mpf('0.76'),mp.mpf('0.5')+mp.j*mp.sqrt(3)/2]:
    for ell in [3,5]:
        for r in range(3):
            k=ell**r
            for x in [mp.mpf('0.071'),mp.mpf(1)/ell**3]:
                sr=sum(B_real((x+t)/k,tau) for t in range(k))
                tr=k*B_real(x,k*tau)
                assert ae(sr,tr),(tau,ell,r,x,sr,tr)
                distribution+=1

# Multiplier of the normalized Serre function is a root of unity; test arbitrary z.
multipliers=0
for tau in [mp.j,mp.mpf('0.23')+mp.j*mp.mpf('0.76'),mp.mpf('0.5')+mp.j*mp.sqrt(3)/2]:
    z=mp.mpf('0.12')+mp.mpf('0.09')*tau
    for a,b,n in [(1,0,3),(0,1,5),(2,1,7),(1,2,5)]:
        qt=(mp.mpf(a)+mp.mpf(b)*tau)/n
        sq,zq,eta=sigma_and_zeta(qt,tau,1)
        Bq=zq-eta*qt+2*mp.pi*1j*mp.mpf(b)/n
        def normalized(x):
            s0,_,_=sigma_and_zeta(x-qt,tau,1)
            s1,_,_=sigma_and_zeta(x,tau,1)
            return s0/(s1*sq)*mp.exp((zq-Bq)*x)
        for l1,l2 in [(1,0),(0,1),(1,1)]:
            shift=l1+l2*tau
            assert ae(normalized(z+shift)/normalized(z),mp.exp(2*mp.pi*1j*mp.mpf(a*l2-b*l1)/n))
            multipliers+=1

# Exact scalar subgroups and dimensions.
groups=0
for ell in [3,5,7]:
    for a in range(2,7):
        for b in range(1,a):
            N=ell**a
            M=ell**(a-b)
            expected=set(range(1,N,ell**b))
            g=1+ell**b
            actual={pow(g,k,N) for k in range(M)}
            assert actual==expected
            for j in range(a-b+1):
                r=a-b-j
                assert {pow(g,ell**j*k,N) for k in range(ell**r)}==set(range(1,N,ell**(b+j)))
                assert 1+sum((ell-1)*ell**(i-1) for i in range(1,j+1))==ell**j
                if j:
                    assert pow(1+ell**(b+j-1),ell,ell**(b+j))==1
                    assert (1+ell**(b+j-1))%ell**(b+j)!=1
                groups+=1
print(f"Order-three algebraic fixture: 4 assertions; {distribution} distribution checks; {multipliers} Serre multiplier checks; {groups} exact subgroup/dimension fixtures")

import sympy as sp
X=sp.symbols("X")
eisenstein=0
for ell in (3,5,7):
    for j in (1,2,3):
        coeff=sp.Poly(sp.cyclotomic_poly(ell**j,X).subs(X,X+1),X).all_coeffs()
        assert coeff[0]==1 and coeff[-1]==ell
        assert all(int(c)%ell==0 for c in coeff[1:])
        eisenstein+=1
print(f"{eisenstein} exact shifted cyclotomic Eisenstein checks")
