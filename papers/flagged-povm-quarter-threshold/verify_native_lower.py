from fractions import Fraction as Q
from math import sqrt
from math import isclose
from random import Random

L=Q(2709,1000); C=Q(12,5)
assert L-1-1/C>0 and C*(L-1-1/C)**2>4
def g(x):
    return L+(L-1)*x/(1-x)
def balanced(d,h,q):
    k=(h+q-1)//q
    a,r=divmod(h,k)
    assert a+bool(r)<=q
    return (k-r)*g(Q(a,d))+r*g(Q(a+1,d))
W=(Q(0),0,0);n=0
for d in range(16,50):
    for h in range(1,int(L*d)+1):
        v=C*L+(balanced(d,h,d//2)-L)/Q(h,d)
        W=max(W,(v,d,h))
        n+=1
assert W==(Q(67579951,4510000),17,41) and W[0]<15
print(n,"finite rational cost checks; maximum inverse bound",W)

def slope(q):
    return max((k*g(x/k)-L)/x for k in range(1,7)
      for x in [(k-1)*q,min(k*q,L)] if 0<x and (k-1)*q<=x<=L)
assert slope(Q(25,51))==Q(38080629,4525000)<Q(421,50)
assert C*(L+12*(L-1)/50**2)+Q(421,50)==Q(11672881,781250)<15
assert slope(Q(1,2))==Q(29217,3500)
assert C*L+slope(Q(1,2))==Q(259863,17500)
print("Exact infinite-d affine envelopes, rounding budget and asymptotic threshold verified.")

# Validate the probability algebra for arbitrary scalar precursor repair budgets.
rng=Random(721)
for _ in range(1000):
    d=rng.randrange(2,61); n=rng.randrange(d,3*d+1)
    q=[Q(rng.randrange(1,100)) for k in range(n)]
    q=[x/sum(q) for x in q]
    v=Q(1,15)
    c=[x*(1-v)*Q(rng.randrange(0,1000),1000) for x in q]
    fail=1-v-sum(c)
    if fail:
        probs=[((1-v)*x-y)/fail for x,y in zip(q,c)]
        assert all(0<=p<=1 for p in probs) and sum(probs)==1
        assert all(y+fail*p==(1-v)*x for x,y,p in zip(q,c,probs))
print("1000 exact pooled-failure label-calibration instances")
print(f"Analytic constant {1/((1+4**(1/3))**3-2):.9f}; universal 1/15; asymptotic lower {float(Q(17500,259863)):.9f}")

import numpy as np
rng=np.random.default_rng(930312)
def hmat(a,b):
    return (rng.normal(size=(a,b))+1j*rng.normal(size=(a,b)))/sqrt(2)
count=0
for d in range(2,12):
    for _ in range(20):
        n=2*d+1
        Z=hmat(d,n)
        l,U=np.linalg.eigh(Z@Z.conj().T)
        Z=(U*(1/np.sqrt(l)))@U.conj().T@Z
        M=np.array([np.outer(z,z.conj()) for z in Z.T])
        alpha=np.trace(M,axis1=1,axis2=2).real
        groups=[np.arange(j,min(j+d//2,n)) for j in range(0,n,d//2)]
        lam=max(np.linalg.eigvalsh(M[S].sum(axis=0))[-1] for S in groups)+1e-12
        I=np.eye(d)
        native=[]
        for S in groups:
            U0,_,_=np.linalg.svd(Z[:,S],full_matrices=True)
            h=len(S); K=U0[:,:h]@U0[:,:h].conj().T
            X=U0[:,:h].conj().T@Z[:,S]/sqrt(lam)
            eig,V=np.linalg.eigh(np.eye(h)-X.conj().T@X)
            Y=(V*np.sqrt(np.maximum(eig,0)))@V.conj().T
            W=U0[:,:h]@X+U0[:,h:2*h]@Y
            assert np.linalg.norm(W.conj().T@W-np.eye(h))<1e-10
            # Exact form after averaging phases/permutations on W-perp.
            term=(1-alpha[S]/lam)/(d-h)
            F=M[S]/lam+term[:,None,None]*(I-K)
            native.append((S,h,K,F))
        v=.01
        c=np.zeros(n); prec=np.zeros_like(M)
        for S,h,K,F in native:
            c[S]=v*(lam-alpha[S])/(d-h)
            prec[S]=v*lam*F+c[S,None,None]*K
        assert v*lam*len(groups)+sum(c)<=1+1e-12
        assert np.max(abs(prec-(v*M+c[:,None,None]*I)))<1e-10
        fail=I-prec.sum(axis=0)
        w=(1-v)*alpha/d-c
        assert np.min(w)>-1e-11 and np.max(abs(fail-sum(w)*I))<1e-10
        out=prec+w[:,None,None]/sum(w)*fail
        assert np.max(abs(out-(v*M+(1-v)*alpha[:,None,None]*I/d)))<1e-10
        count+=1
print(count,"complex POVM native dilation, repair and final-noise checks")
