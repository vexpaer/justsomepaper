from fractions import Fraction as F
from functools import lru_cache
from math import factorial,comb,isqrt
from itertools import product

@lru_cache(None)
def factors(n):
    z=n; out={}
    for p in range(2,isqrt(n)+1):
        while z%p==0: out[p]=out.get(p,0)+1;z//=p
        if z==1: break
    if z>1:out[z]=out.get(z,0)+1
    return out
def chi(n): return 1 if n%3==1 else -1
def divs(n):
    ds=[1]
    for p,e in factors(n).items():ds=[v*p**j for v in ds for j in range(e+1)]
    return sorted(ds)
def coeff(A,d):
    b=F(A*chi(d))
    for p in factors(A//d):b*=1-F(chi(p),p)
    assert b.denominator==1
    return int(b)
def altan(q,n): return sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
# Machin formula bounds; n odd upper, even lower.
pilo=F(3141592653589793238,10**18);pihi=pilo+F(1,10**18)
assert pilo<16*altan(5,32)-4*altan(239,33)<16*altan(5,33)-4*altan(239,32)<pihi
def sinpart(x,n):return sum(((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n)),F(0))
def cospart(x,n):return sum(((-1)**j*x**(2*j)/factorial(2*j) for j in range(n)),F(0))
@lru_cache(None)
def grid(M,k):
    if M==1:return (F(1),F(1)) if k==0 else (F(1,2),F(1,2))
    # rational outward Taylor, all args strictly below pi/2
    sl=sinpart(pilo/(2*M),10);su=sinpart(pihi/(2*M),11)
    if k==0:cl=cu=F(1)
    else:cl=cospart(pihi/(3*M),10);cu=cospart(pilo/(3*M),11)
    assert 0<sl<=su and 0<cl<=cu
    return cl/su,cu/sl
@lru_cache(None)
def exact(A,k):
    lo=hi=F(0)
    for d in divs(A):
        c=coeff(A,d);l,u=grid(A//d,k)
        lo+=c*(l if c>=0 else u);hi+=c*(u if c>=0 else l)
    return lo,hi
def criterion(A,Q):
    for k in (0,1):
        _,s=exact(A,k)
        ck=F(1) if k==0 else F(1,2)
        delt=chi(A)*(F(1) if k==0 else -F(1,2))
        assert s>=ck
        if (s-ck)**2>=(AQ:=A*Q+1)*(A-delt)**2:return False
    return True
# CRT coefficient and independent direct histogram replay. Different unit quadratic
# multipliers do not affect the predicted histogram.
pairs=0;rows=0
for A in [5,7,11,13,17,19,25,35,49,55,65,77,85,91,121,125,175,245,275,385,455]:
    ds=divs(A);cs={d:coeff(A,d) for d in ds}
    n=[sum(c for d,c in cs.items() if t%d==0) for t in range(A)]
    assert min(n)>=0 and sum(n)==A*A
    for z in [1,2]:
        h=[0]*A
        for x,y in product(range(A),repeat=2):
            h[z*(x*x+3*y*y)%A]+=1;pairs+=1
        assert h==n
        rows+=A
    # compare exact divisor formula to elementary uniform error bound
    B=sum((abs(F(cs[d],A))/(A//d) for d in ds),F(0))
    for k in (0,1):
        lo,hi=exact(A,k)
        assert lo>=2*A*A/pihi-A*B and hi<=2*A*A/pilo+A*B
print("direct quadratic pairs",pairs,"histogram entries",rows,"PASS")
# Previous Hermite interpolation comparison (exact fractions).
nodes={2:[F(1,2)],4:[F(4,5),F(3,10)],6:[F(9,10),F(5,8),F(2,9)],10:[F(24,25),F(21,25),F(13,20),F(5,12),F(1,7)]}
old={}
for m,ts in nodes.items():
    a=[[F(1)]*(m+2)]
    for t in ts:
        x=t*t;a += [[x**j for j in range(m+1)]+[t],[F(0)]+[j*x**(j-1) for j in range(1,m+1)]+[1/(2*t)]]
    for j in range(m+1):
        l=next(k for k in range(j,m+1) if a[k][j]);a[j],a[l]=a[l],a[j];z=a[j][j];a[j]=[v/z for v in a[j]]
        for k in range(m+1):
            if k!=j:
                z=a[k][j];a[k]=[x-z*y for x,y in zip(a[k],a[j])]
    cs=[r[-1] for r in a];old[m]=(sum(c*F(comb(2*j,j),4**j) for j,c in enumerate(cs)),sum(c*F(1,4)**j for j,c in enumerate(cs)))
def oldcrit(A,Q):
    eps=chi(A)
    for m,(a,t) in old.items():
        if m>=min(factors(A)):continue
        if all((a*A*A+eps*(z-a)*A-z)**2<(A*Q+1)*(A-eps*w)**2 for z,w in [(F(1),F(1)),(t,-F(1,2))]):return True
    return False
n=passed=previous=0;new=[]
for A in range(5,708,2):
    f=factors(A)
    if min(f)<5:continue
    for Q in range(7,A,2):
        if A*2>=5*Q or A*Q>200000:continue
        fq=factors(Q)
        if len(fq)!=1 or next(iter(fq))<=max(f):continue
        n+=1;yes=criterion(A,Q);pr=oldcrit(A,Q)
        assert not pr or yes
        passed+=yes;previous+=pr
        if yes and not pr:new.append((A*Q,A,Q))
new.sort()
print("eligible",n,"prior certificate",previous,"exact certificate",passed,"new",len(new))
print("new smallest",new[:15]);print("new highest ratio",max(new,key=lambda e:F(e[1],e[2])) if new else None)
print("ALL_CHECKS_PASSED")
