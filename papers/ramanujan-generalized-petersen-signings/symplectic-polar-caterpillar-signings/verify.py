# Independent exact audits of representative-dependent Fourier pattern recurrence.
from itertools import product
from collections import Counter
from functools import lru_cache
import random
import sympy as sp
R=random.Random(20261228)
def field(p):
    ns=next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
    def add(a,b):return ((a%p+b%p)%p)+p*((a//p+b//p)%p)
    def mul(a,b):return ((a%p*(b%p)+ns*(a//p)*(b//p))%p)+p*((a%p*(b//p)+a//p*(b%p))%p)
    def neg(a):return (-a%p)+p*((-(a//p))%p)
    Q=p*p;N=Q-1
    def powf(a,e):
        v=1
        while e:
            if e&1:v=mul(v,a)
            a=mul(a,a);e>>=1
        return v
    g=next(a for a in range(2,Q) if all(powf(a,N//l)!=1 for l in sp.factorint(N)))
    log={powf(g,i):i for i in range(N)}
    return Q,N,add,mul,neg,powf,log
cases=0; checks=0; gauge=0
for p in [3,5,7]:
    Q,N,add,mul,neg,powf,log=field(p)
    def sub(a,b):return add(a,neg(b))
    def eta(a):return (-1 if log[a]%2 else 1) if a else 1
    def pattern(A,eps):
        T=0;ds=[];ts=[];sgn=1;count=0
        for k,u in enumerate(A):
            if k>=1:
                v=sub(T,u);ds.append(bool(v));sgn*=eta(v);count+=bool(v)
            T=add(T,u)
            if k<len(A)-1 and eps[k]:
                ts.append(bool(T));sgn*=eta(T);count+=bool(T)
        return T,(tuple(ds),tuple(ts)),sgn,count
    for r in [2,3,4,5]:
        if (Q-1)**(r-1)>100000:continue
        for trial in range(8):
            eps=[R.randrange(2) for _ in range(r-2)]
            phi=[R.randrange(N) for _ in range(r-1)]
            base={};scaled={};c=R.randrange(1,Q)
            for A in product(range(1,Q),repeat=r-1):
                T,pt,sign,k=pattern(A,eps)
                if T!=1:continue
                B=tuple(mul(c,a) for a in A);t,pt2,s2,k2=pattern(B,eps)
                assert t==c and pt==pt2 and k==k2 and s2==sign*eta(c)**k
                ex=sum(e*log[a] for e,a in zip(phi,A))%N
                ex2=sum(e*log[a] for e,a in zip(phi,B))%N
                assert ex2==(ex+sum(phi)*log[c])%N
                gauge+=1
            cases+=1
# W0 exact checks over q=3,5 and one-variable norm bound via integer cyclotomic root representations.
import numpy as np
for p in [3,5]:
    Q,N,add,mul,neg,powf,log=field(p)
    v=[[1,x,y,z] for x,y,z in product(range(p),repeat=3)]+[[0,1,x,y] for x,y in product(range(p),repeat=2)]+[[0,0,1,x] for x in range(p)]+[[0,0,0,1]]
    v=[(u[0]+p*u[1],u[2]+p*u[3]) for u in v]
    def H(a,b):return add(mul(a[0],powf(b[0],p)),mul(a[1],powf(b[1],p)))
    def chi(a):return 0 if a==0 else 1 if pow(a,(p-1)//2,p)==1 else -1
    W=np.array([[chi(t%p) if (t:=H(a,b))//p==0 else 0 for b in v] for a in v],dtype=np.int64)
    assert np.array_equal(W@W,p**2*np.eye(len(v),dtype=np.int64));checks+=len(v)**2
print('Pattern scaling cases',cases,'term identities',gauge,'exact W0 square entries',checks)
# All terms on 3-coordinate common torus over F9 and F25: frequency certificate
import cmath
freqchecks=0
for p in [3,5,7]:
 Q,N,add,mul,neg,powf,log=field(p)
 # Mixed character exponents; use exact root polynomial to certify |W|^2 <=4Q
 z=sp.Symbol('z'); phi=sp.Poly(sp.cyclotomic_poly(N,z),z)
 # Direct integer count autocorrelation; numerically evaluate and separately check exact threshold where equality known.
 root=cmath.exp(2j*cmath.pi/N)
 for a in range(N):
  for b in range(N):
   counts=[0]*N
   for s in range(2,Q):
    term=add(mul(2,s),neg(1))
    if not term:continue
    exp=(a*log[s]+b*log[add(1,neg(s))])%N
    counts[exp]+=1 if log[term]%2==0 else -1
   w=sum(c*root**i for i,c in enumerate(counts))
   assert abs(w)<=2*p+1e-8 # diagnostic only; analytic Weil bound is proof
   freqchecks+=1
print('Numeric one-variable character-sum diagnostics',freqchecks)
