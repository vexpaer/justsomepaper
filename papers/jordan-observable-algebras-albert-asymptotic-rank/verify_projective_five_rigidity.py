"""Rational lag identities and randomized stability diagnostics for Corollary 5.81."""
from fractions import Fraction as F
from itertools import product
from random import Random
import numpy as np

def conv(f,h):
    return [tuple(sum(f[i]*h[j][d] for i in range(len(f))
                      for j in range(len(h)) if i+j==k)
                  for d in range(len(h[0]))) for k in range(len(f)+len(h)-1)]
def lag(x,y,k):
    return sum(a*b for l in range(len(y)) if 0<=l+k<len(x)
               for a,b in zip(x[l+k],y[l]))
def mul(a,s):return tuple(x*s for x in a)
def add(a,b,s=1):return tuple(x+s*y for x,y in zip(a,b))
def lags(x,y):return [lag(x,y,k) for k in range(-4,5)]

N=0; nonortho=0
for p,t,tv in product(range(1,14),range(-4,5),range(1,8)):
    r=F(p,9); u=(F(1),F(0));v=((1-r*r)/(1+r*r),2*r/(1+r*r))
    h=[mul(add(u,v),F(1,2)),(F(0),F(t,5)),mul(add(u,v,-1),F(1,2))]
    a,b,c=F(7,tv+3),F(11,tv+8),F(3,tv+5)
    X=[c,a,b];Y=[b,a,c];x=conv(X,h);y=conv(Y,h)
    S0=lag(h,h,0);assert lag(h,h,1)==lag(h,h,2)==0
    nonortho+=bool(sum(j*k for j,k in zip(h[0],h[1])))
    for v,w in ((X,X),(X,Y),(Y,Y),(Y,X)):
        assert lags(conv(v,h),conv(w,h))==[q*S0 for q in lags([(i,) for i in v],[(i,) for i in w])]
    N+=1
assert nonortho>=500

def correct(h,eps):
    x,y,z=h.copy()
    p,q=np.linalg.norm(x),np.linalg.norm(z)
    if max(p,q)<=eps: x*=0;z*=0
    elif p>=q: z-=np.dot(x,z)/p**2*x
    else: x-=np.dot(x,z)/q**2*z
    u,v=x+z,x-z
    p,q=np.linalg.norm(u),np.linalg.norm(y)
    if max(p,q)<=eps: return np.zeros_like(h)
    if p>=q: y-=np.dot(u,y)/p**2*u
    else:
        w=u-np.dot(y,u)/q**2*y
        v=v*(np.linalg.norm(w)/p) if p else v
        u=w
    return np.array([(u+v)/2,y,(u-v)/2])

rng=np.random.default_rng(41081)
max_ratio=0.0
for _ in range(12000):
    H=rng.normal(size=(3,5))
    ng=rng.normal(size=5);ng/=np.linalg.norm(ng)
    for i in (0,2): H[i]*=10**rng.uniform(-5,0)
    eps=10**rng.uniform(-8,-2)
    H=correct(H,0)
    H+=eps*rng.normal(size=H.shape)
    C=correct(H,eps)
    assert abs(np.dot(C[0],C[2]))<=1e-12
    assert abs(np.dot(C[1],C[0]+C[2]))<=1e-12
    max_ratio=max(max_ratio,np.linalg.norm(H-C)/eps)
assert max_ratio<12
print(f'{N} rational equal-Gram cases ({nonortho} nonorthogonal); '
      f'12000 perturbation diagnostics, max correction/eps={max_ratio:.4f}')
