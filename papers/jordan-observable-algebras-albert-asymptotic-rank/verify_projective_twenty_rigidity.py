#!/usr/bin/env python3
"""Exact replay for the twenty-power equality family and Gram correction.
The continuous incidence/dual and polar-factor distance estimates are analytic.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(20261222)
d = 18
zero = [Q(0)] * d

def add(u,v): return [a+b for a,b in zip(u,v)]
def sub(u,v): return [a-b for a,b in zip(u,v)]
def scale(a,v): return [a*b for b in v]
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def proj(v,u): return scale(dot(v,u)/dot(u,u),u)
def autocor(h,k): return sum(dot(h[i+k],h[i]) for i in range(len(h)-k))
def lag(x,y,k):
    return sum(dot(x[i],y[j]) for i in range(len(x)) for j in range(len(y)) if i-j==k)
def conv(s,h):
    return [ [sum(s[j]*h[i-j][t] for j in range(len(s)) if 0<=i-j<len(h))
              for t in range(d)] for i in range(len(s)+len(h)-1)]

def factor(h,u):
    out=[zero[:] for _ in range(len(h)+1)]
    for i,v in enumerate(h):
        w=proj(v,u)
        out[i]=add(out[i],sub(v,w))
        out[i+1]=add(out[i+1],w)
    return out

def check_psd(g):
    m=[row[:] for row in g]
    for k in range(len(m)):
        assert m[k][k]>=0
        if m[k][k]==0:
            assert all(m[k][j]==0 for j in range(k+1,len(m)))
            continue
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                m[i][j]-=m[i][k]*m[k][j]/m[k][k]

def check_filter(h):
    s=[autocor(h,k) for k in range(18)]
    assert s==[Q(1)]+[Q(0)]*17
    # Integer specialization of a^2=b(b+c); no norm identities needed.
    a,b,c=30,25,11
    X,Y=[c,a,b],[b,a,c]
    x,y=conv(X,h),conv(Y,h)
    for k in range(-19,20):
        expected=sum(X[i]*Y[j] for i in range(3) for j in range(3) if i-j==k)
        assert lag(x,y,k)==expected
        for u,v,poly in [(x,x,X),(y,y,Y)]:
            want=sum(poly[i]*poly[j] for i in range(3) for j in range(3) if i-j==k)
            assert lag(u,v,k)==want
    # Peel in reverse using rank-one projections of highest nonzero coefficient.
    test=h[:]
    while len(test)>1:
        if dot(test[-1],test[-1])==0:
            test=test[:-1]
            continue
        u=test[-1]
        assert dot(u,test[0])==0
        recovered=[add(sub(test[j],proj(test[j],u)),proj(test[j+1],u))
                   for j in range(len(test)-1)]
        assert factor(recovered,u)==test
        assert all(autocor(recovered,k)==(1 if k==0 else 0)
                   for k in range(len(recovered)))
        test=recovered
    assert dot(test[0],test[0])==1

filters=0
for _ in range(320):
    h=[[Q(1)]+[Q(0)]*(d-1)]
    for j in range(17):
        u=[Q(rng.randint(-3,3)) for _ in range(d)]
        if not any(u): u[0]=Q(1)
        h=factor(h,u)
    check_filter(h); filters+=1

# Triangular extraction for arbitrary rational, not necessarily inner filters.
triangular=0
for _ in range(600):
    h=[[Q(rng.randint(-5,5),rng.randint(1,5)) for _ in range(d)] for j in range(18)]
    S=[autocor(h,k) for k in range(18)]
    a,b,c=30,25,11; M=a*a+2*b*c
    x,y=conv([c,a,b],h),conv([b,a,c],h)
    base={-2:c*c,-1:2*a*c,0:M,1:2*a*b,2:b*b}
    lags=[-19,-18,17,-16,15,-14,13,-12,11,10,-9,8,-7,6,-5,4,3]
    checks=[(k,sum(z*S[abs(k-i)] for i,z in base.items() if abs(k-i)<len(S))) for k in lags]
    assert [min(abs(k-i) for i in base if abs(k-i)<len(S)) for k in lags]==list(range(17,0,-1))
    for k,val in checks:
        assert lag(x,y,k)==val; triangular+=1
    # Exact Gram repair; row norm upper bounds the operator norm correction.
    K=[[dot(u,v) for v in h] for u in h]
    L=[[K[i][j]+(1-S[0])/18 if i==j else
        K[i][j]-S[abs(i-j)]/(18-abs(i-j))
        for j in range(18)] for i in range(18)]
    a0=max(sum(abs(K[i][j]-L[i][j]) for j in range(18)) for i in range(18))
    G=[[(L[i][j]+(a0 if i==j else 0))/(1+18*a0) for j in range(18)] for i in range(18)]
    check_psd(G)
    assert sum(G[i][i] for i in range(18))==1
    for k in range(1,18):
        assert sum(G[i+k][i] for i in range(18-k))==0

print(f'{filters} rational constant-norm factorisations and reverse peels; '
      f'{triangular} exact lag identities and 600 exact PSD repairs: PASS')

# Outward rational bounds for the small positive residual coefficient.
lo,hi=Q(366025,1000000),Q(366026,1000000)
assert (2*lo+1)**2<3<(2*hi+1)**2
bl,bu=Q(622,1000),Q(6234,10000)
assert 8*bl-3*lo>0 and (8*bl-3*lo)**2<16-7*hi**2
assert 8*bu-3*hi>0 and (8*bu-3*hi)**2>16-7*lo**2
assert Q(410,1000)<1-hi/bl<1-lo/bu<Q(413,1000)
B=Q(413,1000)
assert 1-3*B+B**2+B**3>0 and -3+2*B+3*B**2<0
print('strict eighth-power residual coefficient and radical bounds: PASS')

assert 1-2*B>0
print('positive eighth dual multiplier: PASS')

# zeta=beta-2 beta^2-beta^3+beta^4 strictly between 0 and beta.
A=Q(410,1000)
assert A-2*B**2-B**3+A**4>0
assert -2*A**2-A**3+B**4<0
# Fifth-only plus combined blocks total beta, seventh theta.
print('strict positive combined fifth/ninth weight and original residual: PASS')

assert 1-3*B+B**2+B**3>0
print("strict positive tenth all-pass multiplier: PASS")

assert -1+3*A-3*A**3>0 and 3-9*B**2>0
print("positive eleventh all-pass multiplier: PASS")

# g12/gamma = 1−4β+3β²+2β³−β⁴.
assert 1-4*A+3*B**2+2*B**3-A**4<0
# The available fifth-only mass exceeds the needed normalized coefficient
# (gamma=sqrt(beta*(1+beta))<1 on this interval).
assert 4*B-1-3*A**2-2*A**3+B**4 < 2*A**2+A**3-B**4
# Tail budget from the damped trigonometric recurrence, using rational endpoints.
assert B**2*(1+B)<Q(1,4)
assert (1-3*A+A**2+A**3)/2<Q(36,10000)
assert B*(-1+3*B-3*B**3)<Q(115,10000)
assert (3*A-1)/(4*B)>Q(37,100)**2
assert Q(64,100)**2<A and Q(643,1000)**2>B
assert (Q(36,10000)+(Q(115,10000)/Q(64,100)+Q(36,10000))/Q(37,100))*B/(1-Q(643,1000))<Q(8,100)
assert 2*A**2+A**3-B**4>Q(37,100)
print("negative twelfth coefficient and full residual funding budget: PASS")

# g13 is positive by direct outward interval substitution.
assert A**5+2*A**4-5*B**3-2*B**2+4*A-1>0
print("positive thirteenth dual multiplier: PASS")

# g14/gamma=1−5β+6β²+2β³−4β⁴: decreasing throughout [A,B].
assert -5+12*B+6*B**2-16*A**3 < 0
assert 1-5*A+6*A**2+2*A**3-4*A**4 < 0
print("negative fourteenth multiplier covered by the full tail funding bound: PASS")

# P15=g15/beta; outward derivative bound proves positive on [A,B].
assert -Q(7,100)<-6*B**5+10*A**4+28*A**3-18*B**2-10*B+5
assert -6*A**5+10*B**4+28*B**3-18*A**2-10*A+5<Q(7,100)
assert -A**6+2*A**5+7*A**4-6*A**3-5*A**2+5*A-1-Q(7,100)*(B-A)>0
print("positive fifteenth multiplier: PASS")

# g16/gamma = beta^6+2 beta^5-9 beta^4+10 beta^2-6 beta+1.
# Direct outward bound on the derivative and right endpoint.
# A tighter subdivision is used because the terms partly cancel.
for i in range(30):
    l=A+(B-A)*Q(i,30); u=A+(B-A)*Q(i+1,30)
    assert 6*l**5+10*l**4-36*u**3+20*l-6>0
assert B**6+2*B**5-9*B**4+10*B**2-6*B+1<0
print("negative sixteenth multiplier; full tail funding bound applies: PASS")

# Derive the multiplier polynomial directly from the all-pass
# recurrence, not from its decimal value. Odd g_j are beta*O_j,
# even g_j are gamma*E_j, gamma=beta*sqrt(1+beta).
def plus(P,R):
    return [ (P[i] if i<len(P) else 0)+(R[i] if i<len(R) else 0)
             for i in range(max(len(P),len(R))) ]
def minus(P): return [-t for t in P]
def beta_times(P): return [0]+P
def trim(P):
    while len(P)>1 and P[-1]==0:P.pop()
    return P
O,E=[-1],[1] # g3=-beta, g4=gamma
for h in range(5,18):
    if h%2: O=trim(minus(plus(plus(E,beta_times(E)),beta_times(O))))
    else: E=trim(minus(plus(O,beta_times(E))))
assert O==[-1,6,-9,-5,15,0,-5] # g17/beta
assert E==[1,-6,10,0,-9,2,1]  # g16/gamma
print("exact polynomial all-pass recurrence through g17: PASS")

for i in range(30):
    l=A+(B-A)*Q(i,30); u=A+(B-A)*Q(i+1,30)
    assert -5*u**6+15*l**4-5*u**3-9*u**2+6*l-1>0
print("positive seventeenth all-pass multiplier: PASS")

# Exact signs of future dual coefficients, independent of geometric realizability.
# A tight beta interval is derived from rational square-root enclosures.
from math import isqrt
S=10**28
def sqrt_bounds(x):
    k=isqrt((x.numerator*S*S)//x.denominator)
    assert Q(k,S)**2<=x<Q(k+1,S)**2
    return Q(k,S),Q(k+1,S)
dl,du=[(r-1)/2 for r in sqrt_bounds(Q(3))]
rl=sqrt_bounds(16-7*du**2)[0];ru=sqrt_bounds(16-7*dl**2)[1]
bl,bu=(3*dl+rl)/8,(3*du+ru)/8
lo,hi=Q(41189854682067,10**14),Q(41189854682069,10**14)
assert lo<1-du/bl<1-dl/bu<hi
signs=[]
for h in range(18,31):
    if h%2: O=trim(minus(plus(plus(E,beta_times(E)),beta_times(O))));P=O
    else: E=trim(minus(plus(O,beta_times(E))));P=E
    if h==18: assert P==[1,-7,15,-5,-15,9,3,-1]
    if h==19: assert P==[-1,7,-14,-1,25,-9,-12,3,1]
    lower=sum(c*(lo if c>=0 else hi)**i for i,c in enumerate(P))
    upper=sum(c*(hi if c>=0 else lo)**i for i,c in enumerate(P))
    assert lower>0 or upper<0
    signs.append(1 if lower>0 else -1)
assert signs==[-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1]
print('exact rational future dual signs g18..g30 (not geometric constructions): PASS')
