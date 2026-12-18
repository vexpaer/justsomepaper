from fractions import Fraction as Q
from itertools import product
from math import gcd
from mpmath import mp
from sympy import Poly, Rational, cyclotomic_poly, invert, symbols

x = symbols("x")
def index(n):
    return n*sum(gcd(gcd(a,b),n)==1 for a,b in product(range(n),repeat=2))
def rank(rows):
    basis={}
    for rr in rows:
        row=list(map(Q,rr))
        for j in range(len(row)):
            a=row[j]
            if not a: continue
            if j not in basis:
                basis[j]=[v/a for v in row]
                break
            row=[v-a*w for v,w in zip(row,basis[j])]
    return len(basis)
def matrix(n, labs, B):
    f=Poly(cyclotomic_poly(n,x),x,domain="QQ")
    D=f.degree()
    xp=[Poly(x**j,x,domain="QQ").rem(f) for j in range(n)]
    def zeta(j): return xp[j%n]
    rows=[]
    for a,b in labs:
        P=[Poly(0,x,domain="QQ") for _ in range(B+1)]
        if a:
            P[0]=Poly(Rational(a,n)-Rational(1,2),x,domain="QQ")
            for start,bb,sign in [(a,b,-1),(n-a,-b,1)]:
                for d in range(start,B+1,n):
                    for ell in range(1,B//d+1):
                        P[d*ell]+=zeta(bb*ell).mul_ground(sign)
        else:
            t=zeta(b)
            P[0]=((t+1)*invert(t-1,f)).rem(f).mul_ground(Rational(1,2))
            for d in range(n,B+1,n):
                for ell in range(1,B//d+1):
                    P[d*ell]+=zeta(-b*ell)-zeta(b*ell)
        rows.append(tuple(p.nth(j) for p in P for j in range(D)))
    return rows

def u(n,a,b,tau):
    a%=n;b%=n
    assert (a,b)!=(0,0)
    q=mp.exp(2*mp.pi*1j*tau); z=mp.exp(2*mp.pi*1j*b/n)
    if a:
        v=mp.exp(2*mp.pi*1j*tau/n)
        i,j=v**a*z,v**(n-a)/z
        out=mp.mpf(a)/n-mp.mpf(1)/2
        A,B=i,j
    else:
        i,j=q*z,q/z
        out=(z+1)/(2*(z-1))
        A,B=i,j
    qk=q
    for _ in range(20000):
        out-=(A-B)/(1-qk)
        if max(abs(A),abs(B)) < mp.mpf('1e-52'):return out
        A*=i; B*=j; qk*=q
    raise ArithmeticError("Fourier tails")

rows_total=0
for n in range(3,10):
    cap=index(n)//12
    labs=[(a,b) for a,b in product(range(n),repeat=2) if (a,b)!=(0,0)]
    M=matrix(n,labs,cap)
    primitive=[r for r in labs if gcd(gcd(*r),n)==1]
    assert rank(M)==rank(matrix(n,primitive,cap))==len(primitive)//2
    assert rank(M)==rank(matrix(n,labs,cap+2*n))
    lookup=dict(zip(labs,M))
    for prime in range(2,n+1):
        if n%prime or any(prime%d==0 for d in range(2,prime)):continue
        for a,b in labs:
            if a%prime or b%prime:continue
            pre=[lookup[r,s] for r,s in labs if (prime*r-a)%n==(prime*s-b)%n==0]
            assert len(pre)==prime*prime
            assert tuple(map(sum,zip(*pre)))==tuple(prime*z for z in lookup[a,b])
    for a,b in labs:
        assert all(t+s==0 for t,s in zip(lookup[a,b],lookup[-a%n,-b%n]))
    if n%2==0:
        for a,b in [(0,n//2),(n//2,0),(n//2,n//2)]:
            assert not any(lookup[a,b])
    print(n,cap,rank(M))
    rows_total+=len(M)

mp.dps=60
tau=mp.mpc('0.29','1.04')
check=0
for n in range(3,8):
    for a,b in product(range(n),repeat=2):
        if (a,b)==(0,0):continue
        val=u(n,a,b,tau)
        assert abs(u(n,a,b,-1/tau)-tau*u(n,b,-a,tau)) < mp.mpf('1e-43')
        assert abs(u(n,a,b,tau+1)-u(n,a,b+a,tau)) < mp.mpf('1e-43')
        check+=2
print(rows_total,'exact stationary label rows;',check,'independent modular covariance replays')

# A moving duplication relation including the horizontal zero lift and a half period.
def moving(n,a,b,m,tau,Z):
    q=mp.exp(2*mp.pi*1j*tau);v=mp.exp(2*mp.pi*1j*tau/n)
    t=mp.exp(2*mp.pi*1j*(mp.mpf(b)/n+m*Z))
    if a:
        i,j=v**a*t,v**(n-a)/t
        out=-mp.mpf(1)/2
    else:
        i,j=q*t,q/t
        out=(t+1)/(2*(t-1))
    A,B=i,j;qk=q
    for _ in range(10000):
        out-=(A-B)/(1-qk)
        if max(abs(A),abs(B))<mp.mpf("1e-52"):return out
        A*=i;B*=j;qk*=q
    raise ArithmeticError("tail")
for Z in [mp.mpc("0.07","0.08"),mp.mpc("-0.2","0.13")]:
    z=sum(moving(6,a,b,1,tau,Z) for a,b in product([0,3],repeat=2))
    assert abs(z-2*moving(6,0,0,2,tau,Z)+1)<mp.mpf("1e-43")
print("moving zero-lift and half-period duplication replays")
