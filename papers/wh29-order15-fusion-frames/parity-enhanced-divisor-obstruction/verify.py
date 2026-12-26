from fractions import Fraction as F
from math import factorial,comb,isqrt,gcd
from functools import lru_cache
from itertools import product
from collections import Counter
@lru_cache(None)
def factors(n):
    z=n;out={}
    for p in range(2,isqrt(n)+1):
        while z%p==0:out[p]=out.get(p,0)+1;z//=p
        if z==1:break
    if z>1:out[z]=out.get(z,0)+1
    return out
def chi(n):return 1 if n%3==1 else -1
def divs(n):
    d=[1]
    for p,e in factors(n).items():d=[v*p**j for v in d for j in range(e+1)]
    return sorted(d)
def coeff(A,b):
    c=F(A*chi(b))
    for p in factors(A//b):c*=1-F(chi(p),p)
    assert c.denominator==1
    return int(c)
def altan(q,n):return sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
pl=F(3141592653589793238,10**18);pu=pl+F(1,10**18)
assert pl<16*altan(5,32)-4*altan(239,33)<16*altan(5,33)-4*altan(239,32)<pu
scale=10**12
def down(v):return F(v.numerator*scale//v.denominator,scale)
def up(v):return -down(-v)
def cospart(x,n):return sum(((-1)**j*x**(2*j)/factorial(2*j) for j in range(n)),F(0))
@lru_cache(None)
def cosine(z):
    z=z%1;z=min(z,1-z);sign=1
    if z>F(1,4):z=F(1,2)-z;sign=-1
    # exact x endpoints below pi/2; at z=1/4 exact zero.
    if z==F(1,4):return F(0),F(0)
    if z==0:return F(sign),F(sign)
    lo=down(cospart(2*pu*z,10));hi=up(cospart(2*pl*z,11))
    return (lo,hi) if sign>0 else (-hi,-lo)
a=F(8,33);alpha=a/(1+3*a-4*a**3);beta=F(9,73)
assert 0<alpha<F(1,3)
def p(x,k):return x-alpha*(1-(4*x**3-3*x)) if k==0 else x+beta*(1+2*(4*x**3-3*x))
def error_bound(k):return 1+9*alpha if k==0 else 1+18*beta
@lru_cache(None)
def grid(M,k):
    low=high=F(0);L=error_bound(k)
    for t in range(M):
        lo,hi=cosine(F(t,M)-F(k,3));mid=(lo+hi)/2;err=L*(hi-lo)/2
        v=abs(p(mid,k));low+=max(F(0),down(v-err));high+=up(v+err)
    return low,high
@lru_cache(None)
def total(A,k):
    lo=hi=F(0)
    for b in divs(A):
        c=coeff(A,b);l,u=grid(A//b,k)
        lo+=c*(l if c>=0 else u);hi+=c*(u if c>=0 else l)
    return lo,hi
def exactcrit(A,Q):
    if not Q<A<F(8,3)*Q:return False
    for k in (0,1):
        _,S=total(A,k);zero=abs(p(F(1) if k==0 else -F(1,2),k))
        # Tr normalization for k=1, beta coefficient 2beta; trace factor 3beta.
        delta=-chi(A) if k==0 else chi(A)*(F(1,2)-3*beta)
        assert S>=zero
        if (S-zero)**2>=(A*Q+1)*(A+delta)**2:return False
    return True
# numerator bounds from R286 with its ORIGINAL alpha.
cs0=[6246,-1822,5056,503,221,-210,-50,75,44];cs1=[6061,1513,5767,-360,765,100,-155,-10,56];D=10000
def oldcrit(A,Q):
    r0=-D+cs0[0]*A*A+chi(A)*A*sum(cs0[j]*chi(gcd(j,A))*gcd(j,A) for j in range(1,9))
    r1=-38*D+292*cs1[0]*A*A+146*chi(A)*A*sum(cs1[j]*chi(gcd(j,A))*gcd(j,A)*(2 if j%3==0 else -1) for j in range(1,9))
    return r0>0 and r1>0 and D*D*(A-chi(A))**2*(A*Q+1)>r0*r0 and 4*D*D*(146*A+19*chi(A))**2*(A*Q+1)>r1*r1
# exact shift of Weyl matrix trace, including composite unit coefficients.
pairs=0;moduli=[5,7,11,13,25,35,49,55,77,125]
for A in moduli:
    inv2=pow(2,-1,A);inv6=pow(6,-1,A)
    # direct literal trace exponent histogram of unnormalized centered kernel:
    for x,z in product(range(A),repeat=2):
        q=(-(x*x-x*z+z*z)*inv6)%A
        # each trace exponents translates exactly to the corresponding
        # complete-square Gauss sum, using independent direct formula.
        j0=((z-2*x)*pow(3,-1,A))%A
        for j in {0,1,A//2}:
            e=(x*z*inv2+z*(j-x)+(j-x)*j+(j-x)**2*inv2)%A
            ep=(x*z*inv2+z*(j-x)+(x-j)*j+(x-j)**2*inv2)%A
            assert e==(3*inv2*(j+j0)**2+q)%A
            assert ep==(-inv2*(j-z)**2-3*q)%A
            pairs+=2
    # independent quadratic histogram for unit form x^2+3y^2 and nonunits.
    hist=[0]*A
    for x,z in product(range(A),repeat=2):hist[(x*x+3*z*z)%A]+=1
    assert hist==[sum(coeff(A,b) for b in divs(A) if t%b==0) for t in range(A)]
print("trace completion checks",pairs,"quadratic histograms",len(moduli),"PASS",flush=True)
# mean exact outward rational controls using arcsin and sqrt.
def sqrtbound(x):
    q=10**18;k=isqrt(x.numerator*q*q//x.denominator)
    return F(k,q),F(k+1,q)
def asinbound(x,N=24):
    s=sum(F(comb(2*j,j),4**j*(2*j+1))*x**(2*j+1) for j in range(N))
    return s,s+x**(2*N+1)/(1-x*x)
def mean(k):
    x=a if k==0 else F(1,3);al=alpha if k==0 else beta
    sl,su=sqrtbound(1-x*x);l,u=asinbound(x)
    fac=2+(F(2,3) if k==0 else F(4,3))*al*(4*x*x-1)
    return (fac*sl+2*al*l)/pu,(fac*su+2*al*u)/pl
for k in (0,1):
    l,u=mean(k);print("alpha",alpha,"beta",beta,"mean",k,float(l),float(u),"asymptotic ratio ≥",float(1/u**2),flush=True)
    assert u*u*(F(26234,10000) if k==0 else F(27826,10000))<1
# compare all eligible dimensions up to 200000; old R286 against exact criterion.
results=[];elig=0;wins=0;old=0;both=0;lost=[];new=[]
for A in range(5,732,2):
    f=factors(A)
    if min(f)<5:continue
    for Q in range(7,A,2):
        if 3*A>=8*Q or A*Q>200000:continue
        fq=factors(Q)
        if len(fq)!=1 or next(iter(fq))<=max(f):continue
        elig+=1;z=exactcrit(A,Q);o=oldcrit(A,Q)
        wins+=z;old+=o;both+=z and o
        if z and not o:new.append((A*Q,A,Q))
        if o and not z:lost.append((A*Q,A,Q))
print("eligible",elig,"exact",wins,"old R286",old,"both",both,"new",len(new),"old-only",len(lost),flush=True)
print("new smallest",sorted(new)[:12],"highest ratio",max(new,key=lambda a:F(a[1],a[2])),"old-only examples",lost[:6],flush=True)
print("ALL_CHECKS_PASSED",flush=True)
