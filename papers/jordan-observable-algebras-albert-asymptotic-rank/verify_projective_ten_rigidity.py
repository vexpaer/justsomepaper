#!/usr/bin/env python3
"""Exact replay for the ten-power equality family and Gram correction.
The continuous incidence/dual and polar-factor distance estimates are analytic.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(20261222)
d = 8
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
    s=[autocor(h,k) for k in range(8)]
    assert s==[Q(1)]+[Q(0)]*7
    # Integer specialization of a^2=b(b+c); no norm identities needed.
    a,b,c=30,25,11
    X,Y=[c,a,b],[b,a,c]
    x,y=conv(X,h),conv(Y,h)
    for k in range(-9,10):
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
    for j in range(7):
        u=[Q(rng.randint(-3,3)) for _ in range(d)]
        if not any(u): u[0]=Q(1)
        h=factor(h,u)
    check_filter(h); filters+=1

# Triangular extraction for arbitrary rational, not necessarily inner filters.
triangular=0
for _ in range(600):
    h=[[Q(rng.randint(-5,5),rng.randint(1,5)) for _ in range(d)] for j in range(8)]
    S=[autocor(h,k) for k in range(8)]
    a,b,c=30,25,11; M=a*a+2*b*c
    x,y=conv([c,a,b],h),conv([b,a,c],h)
    checks=[(-9,c*c*S[7]),(8,b*b*S[6]+2*a*b*S[7]),(-7,c*c*S[5]+2*a*c*S[6]+M*S[7]),
            (6,b*b*S[4]+2*a*b*S[5]+M*S[6]+2*a*c*S[7]),
            (-5,c*c*S[3]+2*a*c*S[4]+M*S[5]+2*a*b*S[6]+b*b*S[7]),
            (4,b*b*S[2]+2*a*b*S[3]+M*S[4]+2*a*c*S[5]+c*c*S[6]),
            (3,b*b*S[1]+2*a*b*S[2]+M*S[3]+2*a*c*S[4]+c*c*S[5])]
    for k,val in checks:
        assert lag(x,y,k)==val; triangular+=1
    # Exact Gram repair; row norm upper bounds the operator norm correction.
    K=[[dot(u,v) for v in h] for u in h]
    L=[[K[i][j]+(1-S[0])/8 if i==j else
        K[i][j]-S[abs(i-j)]/(8-abs(i-j))
        for j in range(8)] for i in range(8)]
    a0=max(sum(abs(K[i][j]-L[i][j]) for j in range(8)) for i in range(8))
    G=[[(L[i][j]+(a0 if i==j else 0))/(1+8*a0) for j in range(8)] for i in range(8)]
    check_psd(G)
    assert sum(G[i][i] for i in range(8))==1
    for k in range(1,8):
        assert sum(G[i+k][i] for i in range(8-k))==0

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
