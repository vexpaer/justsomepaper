"""Exact rational complex Gaussian Laplace lower bounds for Re(z)>=0, |z|<=3."""
from fractions import Fraction as Q
from math import factorial
S=10**80
def down(v): return v.numerator*S//v.denominator
def up(v): return -down(-v)
def box(v): return (down(v),up(v))
def add(A,B): return (A[0]+B[0],A[1]+B[1])
def neg(A): return (-A[1],-A[0])
def mul(A,B):
    p=[x*y for x in A for y in B]
    return min(p)//S,-(-max(p)//S)
def cmul(A,B):
    ar,ai=A;br,bi=B
    return add(mul(ar,br),neg(mul(ai,bi))),add(mul(ar,bi),mul(ai,br))
def atan_bounds(q,n):
    p=sum(((-1)**k*q**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    term=(-1)**n*q**(2*n+1)/Q(2*n+1)
    return min(p,p+term),max(p,p+term)
a,b=atan_bounds(Q(1,5),16);c,d=atan_bounds(Q(1,239),6)
pi0,pi1=16*a-4*d,16*b-4*c
L,U=Q(12533141373,10**10),Q(12533141374,10**10)
assert L*L<pi0/2 and U*U>pi1/2
co=[(L,U),(Q(-1),Q(-1))]
for k in range(2,80):co.append(tuple(v/k for v in co[k-2]))
co=[(down(a),up(b)) for a,b in co]
alpha=Q(31,10)**2/2
tail=(Q(1254,1000)+Q(31,10))*alpha**40/Q(factorial(40))/(1-alpha/41)
assert tail<Q(1,10**18)
def minabs(A):return 0 if A[0]<=0<=A[1] else min(abs(A[0]),abs(A[1]))
min_sq=None;count=0
for i in range(30):
    for j in range(30):
        if i*i+j*j>900:continue
        x,y=Q(2*i+1,20),Q(2*j+1,20)
        assert x*x+y*y<=Q(31,10)**2
        z=box(x),box(y);val=((0,0),(0,0))
        for a in reversed(co):
            re,im=cmul(val,z)
            val=add(re,a),im
        re,im=val
        # Tail < 1e-18; enlarge by the corresponding fixed-point units.
        err=S//10**18;re=(re[0]-err,re[1]+err);im=(im[0]-err,im[1]+err)
        sq=minabs(re)**2+minabs(im)**2
        min_sq=sq if min_sq is None else min(min_sq,sq)
        assert sq>(Q(29,100)*S)**2,(i,j,float(Q(sq,S*S)),val)
        count+=1
assert Q(1,200)<Q(71,1000)**2
# For |z|<=3 in first quadrant nearest grid center <=sqrt(.005) < .071.
# The Laplace integral is 1-Lipschitz in the right half-plane.
assert Q(min_sq,S*S)>Q(917,10000)
print('PASS',count,'complex grid centers, certified squared norm > .0917 and uniform |G0| > .219')
# Independent exact scalar checks for perturbation and endpoint estimates.
r=Q(1,2000)
assert 1-(1+r)**-2+(1+r)*r*r/(2*(1-r)**3)<Q(1,1000)
assert 4*(1+r)/80==Q(2001,40000)
a=Q(106,125)
assert 1-Q(1,1000)-Q(2001,40000)*3>a
assert 1/a<Q(118,100)
assert U**2/a**3<Q(161,100)**2
assert Q(45,1000)**2>Q(2,1000)
assert Q(318,1000)**2>Q(101,1000)
assert Q(43,100)**2*2*Q(271,100)>1
assert Q(1,2)*(Q(45,1000)*Q(161,100)+Q(318,1000)*Q(43,100)*Q(279,200))<Q(132,1000)
assert Q(1,2)/(1+r)**2>Q(4995,10000)
print('PASS scalar inequalities')
# Constants for the three small-offset regimes. All bounds checked rationally.
assert sum(Q(1,factorial(k)) for k in range(6)) > Q(271,100)
assert sum(Q(1,factorial(k)) for k in range(8))+Q(1,factorial(8))/(1-Q(1,9)) < Q(272,100)
from fractions import Fraction as Q
ln10_lower=2*sum((Q(9,11)**(2*k+1)/Q(2*k+1) for k in range(50)),Q(0))
assert 3500*ln10_lower-1>8058
assert 1-2*r/(1-r)>Q(998,1000)
assert Q(9999,10000)*Q(998,1000)*(8058-Q(51,100)*6400)>4780
assert Q(501,1000)*6400 < Q(68,100)*4780
assert Q(6400)/((1-r)*Q(32,100)**2*4780**2)<Q(3,1000)
assert Q(1,2)/(1-r)<Q(501,1000)
assert Q(1,10)-Q(501,1000)*Q(1,10)>Q(49,1000)
assert 1/((1-r)*Q(49,1000)**2*6400)<Q(66,1000)
assert Q(4995,10000)*Q(1,100)*6400>31
assert 6400/Q(27,10)**31<Q(1,1000)
assert 9*Q(35)**2/128-1>85
assert 9*Q(70)**2/128-1>300
assert 1/((1-r)**2*Q(3996,10000)**2*6400)<Q(1,1000)
assert Q(20,3)*(Q(1,1000000)*2+Q(1,1000))<Q(1,100)
assert 1/(1-r)/Q(85,100)<Q(118,100)
assert Q(118,100)+1/(1-r)<Q(22,10)
assert Q(118,100)*(20/Q(27,10)**41+1/(Q(3996,10000)*Q(27,10)**7))<Q(3,1000)
assert Q(35)/(80*Q(999,1000))<Q(44,100)
assert Q(56,100)*Q(998,1000)>Q(55,100)
assert Q(55,100)-Q(501,1000)==Q(49,1000)
assert Q(35,10)*6400/Q(27,10)**250<Q(1,1000)
assert Q(1,10)/Q(998,1000)<Q(101,1000)
assert Q(899,1000)*80*Q(999,1000)>70
assert 1-Q(1,1000)-4*(1+r)*Q(1,10)>Q(598,1000)
assert r/(1-r)<Q(501,10**6)
assert Q(598,1000)-Q(501,10**6)>Q(597,1000)
assert Q(598,1000)-Q(501,10**6)/Q(1194,1000)>Q(1,2)
# Gaussian tails for t in [.5,.8] are bounded by exp(-.07992 R^2).
k=Q(4995,10000)
assert U**2/(2*k)<Q(1255,1000)**2
assert U**2/(8*k**3)<Q(1256,1000)**2
assert Q(3,10)*80**3/Q(27,10)**511<Q(4,1000)
assert Q(126,100)/(1-r)**2<Q(1262,1000)
assert Q(253,100)/3+Q(2,1000)+Q(3,1000)<1-Q(136,100000)
# Taylor error on [0,6] and tail estimate
assert r*6**3/(3*80*(1-r))<Q(451,10**6)
assert Q(451,10**6)/(1-Q(451,10**6))<Q(452,10**6)
assert U**2/a<Q(137,100)**2
assert Q(452,10**6)*Q(137,100)<Q(62,100000)
assert 1/(6*a*Q(27,10)**15)<Q(1,10**6)
assert 1/(12*k*Q(27,10)**17)<Q(1,10**6)
assert 1/(k*Q(1,2)*80)+Q(62,100000)+Q(2,10**6)<Q(51,1000)
assert Q(219,1000)-Q(132,1000)-Q(51,1000)>Q(136,100000)
print('PASS all small-offset scalar bounds')
