#!/usr/bin/env python3
"""Exact replay for the sharp Wigner--Husimi bound on squeezed number states.
Only Python standard library. No floating point used for assertions."""
from fractions import Fraction as F
from math import factorial, isqrt

S=10**10
EXP=9950124791
DR=200
assert F(EXP,S)<1-F(1,200)+F(1,2*200**2)-F(1,6*200**3)
def dn(a,b):
    return a*b//S
def power(a,n):
    b=S
    for _ in range(n): b=dn(b,a)
    return b
def wigner(n,roots):
    p=[F((-1)**n)]
    for i in range(1,n+1): p.append(-p[-1]*F(2*(n-i+1),i*i))
    q=[F(0)]*(n+1)
    for i in reversed(range(n+1)): q[i]=-p[i]+((i+1)*q[i+1] if i<n else 0)
    assert q[0]==-1
    def horner(cs,x):
        r=F(0)
        for c in reversed(cs): r=x*r+c
        return r
    U=F((-1)**n)
    assert len(roots)==n and all(x+1<y for x,y in zip(roots,roots[1:]))
    for i,k in enumerate(roots):
        a,b=F(k,10**6),F(k+1,10**6)
        assert (-1)**(n+i)*horner(p,a)>0 and (-1)**(n+i)*horner(p,b)<0
        ql,qh=map(sum,zip(*[sorted((c*a**j,c*b**j)) for j,c in enumerate(q)]))
        def ex(x): return sum(x**j/factorial(j) for j in range(51))
        assert b<52
        low=ex(a); high=ex(b)+b**51/factorial(51)/(1-b/52)
        candidates=[v/d for v in [ql,qh] for d in [low,high]]
        U+=2*max((-1)**(n+i)*x for x in candidates)
    return U
def husimi(n,cutoff=None):
    if cutoff is None: cutoff=2**n-n
    radial=[]; e=S
    for j in range(20*DR):
        e=dn(e,EXP); x=S*j//DR; X=S*(j+1)//DR
        r=isqrt(2*x*S)
        d=max((n-1)*S-2*X,2*x-(n-1)*S,0)
        radial.append((dn(e,power(r,n)),dn(dn(e,power(r,n-2)),d)))
    best=None
    k=DR
    while k<DR*cutoff:
        step=1 if k<1600 else 4 if k<4000 else 10
        l=S*k//DR; h=S*min(DR*cutoff,k+step)//DR
        A=isqrt((S+S*S//h)*S//2)
        T=isqrt(max(0,S-(S**3+l*l-1)//(l*l))*S)
        AA=power(A,n); BB=n*dn(power(A,n-2),T)//2
        I=sum(max(dn(y,AA),dn(z,BB)) for y,z in radial)//DR
        L=dn(l,dn(I,I))//factorial(n)
        if best is None or L<best[0]: best=(L,k)
        k+=step
    return best
roots={
    1:[500000], # exact boundary separately
    2:[292893,1707106],
    3:[207887,1147140,3144972],
    4:[161273,872880,2268310,4697535],
    5:[131780,706701,1798212,3542905,6320400],
    6:[111423,594466,1496368,2887571,4918733,7991436],
    7:[96521,513332,1283938,2450176,4091076,6367090,9697863]}
theta={2:F(19,10),3:F(99,50),4:F(11,5),5:F(49,20),6:F(53,20),7:F(11,4)}
def run(n):
    U=wigner(n,roots[n]); assert U<theta[n]
    if n==2: L=F(2)
    elif n==3: L=F(81*157,128*50) # pi>157/50
    elif n==4:
        # Split radial integral at x=1; use e<2.718282.
        # The certified comparison below keeps operation count low.
        assert sum(F(1,factorial(j)) for j in range(12))+F(1,factorial(12))/(1-F(1,13))<F(2718282,10**6)
        assert F(16)*F(10**6,2718282)-4>F(1886,1000)
        assert F(20)*F(10**6,2718282)>F(7357,1000)
        ls=[]
        for k in range(100,1200):
            l,h=F(k,100),F(k+1,100)
            a=(1+1/h)/2
            t_sq=(1-1/l**2)*10**12
            t=F(isqrt(t_sq.numerator//t_sq.denominator),10**6)
            ls.append(l/24*max(8*a*a,F(1886,1000)*a*t+F(7357,1000)*a*a)**2)
        L=min(ls)
    else: L=F(husimi(n)[0],S)
    m=n//2
    gamma2=F(factorial(m)**2) if n%2==0 else F(157,50)*F(factorial(2*m+2),4**(m+1)*factorial(m+1))**2
    assert 2**n * gamma2 / factorial(n)>theta[n]
    assert L>theta[n]
    print(f"n={n}: W upper {float(U):.10f}; G^2 lower {float(L):.10f}")
if __name__=='__main__':
    # e^(1/2) > sum of the first four Taylor terms > 8/5,
    # so W_1=4 e^(-1/2)-1 < 3/2 < pi/2.
    assert sum(F(1,2**i*factorial(i)) for i in range(4))>F(8,5)
    def arct(x,m): return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(m))
    assert 16*arct(F(1,5),6)-4*arct(F(1,239),3)>F(157,50)
    for n in range(2,8): run(n)
