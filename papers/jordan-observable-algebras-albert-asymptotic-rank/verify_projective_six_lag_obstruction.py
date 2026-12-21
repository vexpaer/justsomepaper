"""Exact projection and multiplier checks; independent constrained numerical replay."""
from fractions import Fraction as F
from math import sqrt
import numpy as np
from scipy.optimize import minimize

def add(*vecs): return tuple(map(sum,zip(*vecs)))
def mul(m,a):return tuple(m*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
n=0
for m in range(50,551):
    r=F(1)+F(m,1700); beta=r*r-1
    assert 0<beta<1
    J=2+r*r;z=(F(1),-r,F(1));v3=(F(1),r,beta);v4=(F(0),F(1),r)
    assert dot(z,z)==J and dot(z,v3)==dot(z,v4)==0
    for k in range(13):
        u=beta*k/12;s=(beta-u)/J
        mu3=1-beta+s;mu4=r*(beta-2*s)
        v=(beta-1,-r,-beta-u)
        assert add(v,mul(mu3,v3),mul(mu4,v4))==mul(s,z)
        assert mu3>0 and mu4>0
        assert (s>0)==(u<beta)
        n+=1

rng=np.random.default_rng(22681)
maxerr=0.
for _ in range(60):
    beta=rng.uniform(.05,.55); r=sqrt(1+beta); b=1/sqrt(1+r*r+beta*beta);a=r*b;c=beta*b
    y=np.array([b,a,c,0.,0.,0.]);X=np.array([c,a,b,0.,0.,0.])
    M=X@y; w=np.array([0.,b,a,0.,0.,0.]);p=w@y
    z=np.array([0.,0.,0.,1.,-r,1.]);J=z@z
    v3=np.roll(y,3);v4=np.array([0.,0.,0.,0.,b,a]);v5=np.array([0.,0.,0.,0.,0.,b])
    for u in [0,beta/3,beta]:
        dy=w-p*y+(c-u*b)/J*z
        opt=p*M+sqrt(1-M*M)*np.linalg.norm(dy)
        fvec=np.array([0.,b,a,c,0.,0.])-v3-u*v5
        R=minimize(lambda x:-fvec@x,((1+M)/2)*y,jac=lambda x:-fvec,
                   constraints=[{'type':'ineq','fun':lambda x:1-x@x,'jac':lambda x:-2*x},
                                {'type':'ineq','fun':lambda x:np.array([y@x-M,v3@x,v4@x]),
                                  'jac':lambda x:np.array([y,v3,v4])}],
                   method='SLSQP',options={'ftol':1e-10})
        assert R.success,R
        maxerr=max(maxerr,abs(opt+R.fun))
        assert abs(opt+R.fun)<2e-8
print(f'{n} exact rational certificates; 180 independent constrained optima, maximum discrepancy {maxerr:.3g}')
