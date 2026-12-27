"""Exact constants and independent rational falling-factorial polynomial controls."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
# n>=10^3500 implies m>=10^3499, r>=m/1e8>10^3490.
A=10**100;Y=10**7;rmin=10**3490
assert Q(A,rmin)<Q(1,1000) and Q(1,rmin)+Q(A,rmin)<1/Q(A)
assert 10**8/(1-Q(A,rmin))<2*10**8
assert 2*(1-Q(1,10**3500))>Q(199,100)
assert 1-Q(100,199)>Q(49,100)
assert Q(7,8)**2>Q(1,2)
assert Q(7,8)**2*Q(2,3)*Q(7,4)>Q(1,2)
assert Q(7,8)**2*Q(1,2)>Q(1,4)
assert Q(1,32*(2*10**8)**3)>Q(1,10**28)
assert Q(Y,1)/(Q(199,100)*A)<Q(1,2)
assert Q(2*Y+2*Y**2,A)<Q(3*10**14,A)
assert Q(6*10**14*Y,A)<Q(1,10**70)
assert Y>Q(2*10**8,100)
assert Q(15,10000)*(1-Q(A,rmin))>Q(14,10000)
assert Q(Y**2,2*(2*10**8+Y))>238000
assert Q(Y,2*10**8+Y)==Q(1,21)
assert 21/Q(27,10)**238000<Q(1,10**70)
assert 1/(Q(14,10000)*Q(27,10)**14000)<Q(1,10**70)
assert 2/Q(27,10)**199<Q(1,10**70)
assert Q(1,10**28)-3*Q(1,10**70)>Q(1,10**70)
# Independent exact polynomial controls across k and lambda/k,
# using a rational disk grid and exact complex Horner.
def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def check(k,lam):
    a=[Q(1)]
    for j in range(k):a.append(a[-1]*(k-j)/lam)
    b=[a[i-1]-a[i] for i in range(1,k+1)]+[a[-1]]
    assert all(v>=0 for v in b) and sum(b)==1
    for i,j in product(range(-5,6),repeat=2):
        if i*i+j*j>25:continue
        z=Q(i,5),Q(j,5)
        val=Q(0),Q(0)
        for c in reversed(a):
            v,w=cmul(val,z);val=v+c,w
        assert val[0]**2+val[1]**2>=Q(1,32*k**3)**2
        yield 1
count=0
for k in (2,3,4,5,10,20,50,100):
    for ratio in (Q(1),Q(1001,1000),Q(11,10),Q(2)):
        count+=sum(check(k,k*ratio))
print("PASS scalar rational margins and",count,"exact complex polynomial controls")
