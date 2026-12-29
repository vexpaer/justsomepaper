"""Exact supplementary checks of the new leverage argument, not a proof of the theorem."""
from fractions import Fraction as F
from random import Random
R=Random(29)
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
scale=lambda x,c:[a*c for a in x]
add=lambda x,y:[a+b for a,b in zip(x,y)]
def J(x):
    d=len(x)//2
    return [-a for a in x[d:]]+x[:d]
def proj(x,basis):
    result=[F(0)]*len(x)
    for b in basis: result=add(result,scale(b,dot(b,x)))
    return result
leverage_checks=0
for _ in range(160):
    d=R.randint(2,9); N=2*d
    B=[[F(int(i==j)) for i in range(N)] for j in range(N)]
    for j in range(4*N):
        a,b=R.sample(range(N),2)
        c,s=R.choice([(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(0),F(1))])
        B[a],B[b]=add(scale(B[a],c),scale(B[b],s)),add(scale(B[a],-s),scale(B[b],c))
    m=R.randint(1,N); E=B[:m]; JEp=[J(b) for b in B[m:]]
    x=[scale(b,F(R.randint(1,3))) for b in E]
    ell=[dot(proj(v,JEp),proj(v,JEp)) for v in x]
    bound=max(dot(v,v) for v in x)
    assert sum(ell)<=bound*(N-m); leverage_checks+=1
    for t in [F(1,10),F(1,3),F(1),F(3)]:
        I=[i for i in range(m) if ell[i]<=t]
        assert len(x)-len(I)<=bound*(N-m)/t; leverage_checks+=1
        p=y=im=F(0)
        for i in I:
            v=x[i]; a=[F(R.randint(-4,4),7) for _ in range(N)]
            a0=proj(a,E); a1=add(a,scale(a0,-1))
            assert dot(a1,J(v))**2<=dot(a1,a1)*ell[i]; leverage_checks+=1
            p+=dot(a0,a0); y+=dot(a,a); im+=dot(a,J(v))**2
        assert im<=2*bound*p+2*t*y; leverage_checks+=1
# Parametrization of the unit pair circle and gamma identity.
circle_checks=0
for k in range(1,1001):
    t=F(k,1000); q=(t*t-1)/(t*t+1); im=t/(t*t+1)
    assert q*q+4*im*im==1 and q+1<=4*im*im; circle_checks+=1
gamma_checks=0
for k in range(1,1000):
    g=1+F(k,1000); beta=1-g/2
    norm=beta-beta*beta*(1+g)
    assert norm==beta*g*(g-1)/2 and norm>0
    y=g*beta*beta*(g-1)**2/norm
    assert y==(2-g)*(g-1) and g*(3-g)-y==2; gamma_checks+=1
print(f"Exact rational leverage checks: {leverage_checks}")
print(f"Pair-circle checks: {circle_checks}")
print(f"Tiny-resultant/deficit identities: {gamma_checks}")
print(f"Total: {leverage_checks+circle_checks+gamma_checks}")
