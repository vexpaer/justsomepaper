"""Exact rational margins and independent finite centered-product identities.
These diagnostics do not replace the analytic proof. Python 3, stdlib only.
"""
from fractions import Fraction as R
from math import factorial, comb
from random import Random
C=0
def check(x):
    global C
    assert x
    C+=1
r0=R(1,2000);r1=40;m=10**3499
tau=R(1,10**20);h=R(1,10**30);bmin=R(2,10**7)
eta=R(10**14,m)
check((r0/(1+r0))**2>bmin)
check(bmin*tau*h/(2*41**2)>R(1,10**62))
check(R(1,2)*R(2,10000)-40*h-R(1,m+1)>R(2,10000)/4)
check(R(2,10000)**2/32-40*h-R(1,m+1)>R(1,10**10))
check(2*42**2*41*h<R(4,10**13)**2)
check(R(4,10**13)+40*h+41*h<R(5,10**13))
check(R(4100001,100000)/(1-R(1,100000))<43)
check((43*43*41*h+R(200001,100000)*R(5,10**13))/(2*r0)<R(2,10**9))
check(R(2,10**9)+61*R(5,10**8)+R(5,10**13)<R(4,10**6))
check(r0/2-R(4,10**6)>R(2,10000))
check(R(17,64)<R(52,100)**2)
check(bmin/R(328)>R(6,10**10))
check(328*tau/(1-r1*tau)<1)
check(8*328**2/bmin<R(44,10)*10**12)
check(1/(1-r1*tau)**2<R(1001,1000))
check(R(1,4)-r1*tau/(3*(1-r1*tau))>R(24,100))
# Gaussian numerator bounds squared, using pi < 22/7.
def gauss_sum_bound(a, target):
    # (1 + 1/(2a))*sqrt(pi)/(2sqrt(a)) * 1.001
    return R(1001,1000)**2*(1+1/(2*a))**2*R(22,7)/(4*a)<target**2
check(gauss_sum_bound(R(24,100),6))
check(gauss_sum_bound(R(49,100),R(263,100)))
check(R(999,2000)-r1*tau/(3*(1-r1*tau))>R(49,100))
check(3200*2*eta<R(1,100))
check(R(9,10)*(1-2*eta)>R(8,10))
check(R(9,10)**2*(1-4*eta)>R(8,10)**2)
check(2*R(11,10)**2<3)
check(R(11,10)/R(8,10)**3<3)
check(16*R(m,(m+1)**2)+8*3200*R(1,(m+1)**2)<17)
check(R(11,10)/R(8,10)+1<3)
check(1/R(8,10)**2<2)
check(3*R(1,100)/(R(99,100))<R(4,100))
check(1/(2*R(99,100)**2*R(96,100))<1)
check(R(m,m-2)*(R(9801,10000)+12*eta)<R(981,1000))
check(2*17+18*9*2*eta+4*3<100)
check(100*2*eta<R(1,2))
check(m>602)

# Exponential and tail estimates: e^(-x) <= k!/x^k for positive x.
# All are monotone in m (after replacing n by <=2m).
for c in [R(1,10**62),R(6,10**10)*tau/2,R(9,1000)]:
    check(R(factorial(5),1)/(c*m/2)**5 < R(1,10*m**3))
# Absolute Gaussian tail beyond 6 via exp(-a*36)/(12a), e>2.7.
check(R(10,27)**17/(12*R(49,100)) < R(1,10**6))
check(R(45,2000)**2*R(22,7)/(16*R(999,2000)**3)<R(5,100)**2)
# Independent exact Gaussian-rational polynomial integral, for complex coefficients.
# Tuple of Gaussian rationals: avoid using Python complex or float arithmetic.
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def neg(a):return (-a[0],-a[1])
def scale(a,c):return (a[0]*c,a[1]*c)
def poly_prod(linears):
    p=[(R(1),R(0))]
    for a,b in linears:
        new=[(R(0),R(0))]*(len(p)+1)
        for i,c in enumerate(p):
            new[i]=add(new[i],mul(a,c))
            new[i+1]=add(new[i+1],mul(b,c))
        p=new
    return p
def integral(poly):
    tot=(R(0),R(0))
    for i,c in enumerate(poly):tot=add(tot,scale(c,R(1,i+1)))
    return tot
rng=Random(20261224)
for n in range(3,15):
    for _ in range(30):
        ds=[(R(rng.randrange(-5,6),100),R(rng.randrange(-5,6),100)) for _ in range(n-1)]
        ds.append(neg(tuple(map(sum,zip(*ds)))))
        direct=scale(integral(poly_prod([((R(1),R(0)),neg(add((R(1),R(0)),x))) for x in ds])),n+1)
        e=poly_prod([((R(1),R(0)),x) for x in ds])
        beta=(R(0),R(0))
        for k,x in enumerate(e):beta=add(beta,scale(x,R((-1)**k,comb(n,k))))
        check(direct==beta)
        check(e[1]==(0,0))
print(f'PASS: {C} exact rational comparisons, including 360 centered-product identities and 360 zero-linear-term checks')
