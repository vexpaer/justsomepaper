"""Deterministic sanity checks. These do not prove the asymptotic theorem."""
from fractions import Fraction as Q
from math import sqrt
import numpy as np

for m in range(1,61):
    for f in (4*m, 6*m, 7*m, 20*m, 1234*m):
        d=m+f
        v=Q(f,4*f+3*m)
        s=Q(3*m,4*f+3*m)
        assert (1-s)/4==v and s/m==(1-v)/d
        if f>=6*m:
            diag=Q(f-4*m,f)
            assert 0<v<diag
            # Sum of the flags determines the identity term after stochastic relabeling.
            flag_marginal=v+f*(1-v)/d
            residual_scalar=(flag_marginal-diag)/f
            assert residual_scalar>=0
            assert residual_scalar+(diag-v)/f==(1-v)/d
print("300 exact lower-construction trace and flag-label budget checks")

g=lambda k:(sqrt(k)/(1+sqrt(k)))**2
assert g(1)==.25
for z in range(1,201):
    x=z/137
    for t in (Q(1,7),Q(1,2),Q(3,4)):
        y=x+float(t)*5
        assert g((x+y)/2)+1e-14>=(g(x)+g(y))/2
print("600 concavity spot checks for the rank-budget function")

rng=np.random.default_rng(87341)
rand=lambda a,b:(rng.normal(size=(a,b))+1j*rng.normal(size=(a,b)))/sqrt(2)
count=0
for m in range(2,12):
    for h in range(1,4*m+1):
        A=rand(m,h)
        A/=2.0*np.linalg.norm(A,2)
        lam,U=np.linalg.eigh(np.eye(h)-A.conj().T@A)
        B=(U*np.sqrt(lam))@U.conj().T
        W=np.vstack([A,B])
        assert np.linalg.norm(W.conj().T@W-np.eye(h),2)<1e-11
        count+=1
print(count,"orthogonal column-dilation checks")

count=0
for m in range(2,12):
    for f in (1,2,3,7,20,50):
        d=m+f
        for _ in range(10):
            W,_=np.linalg.qr(rand(d,d))
            labels=rng.integers(0,2*m,size=d)
            H=rand(m,2*m);H/=np.linalg.norm(H,axis=0)
            K=np.zeros((m,m),dtype=complex)
            X=K.copy(); loss=0
            for i in set(labels):
                T=H[:,i,None]@H[:,i,None].conj().T
                L=W[:m,labels==i]@W[:m,labels==i].conj().T
                b=np.trace(T@L).real
                loss+=np.trace(L).real-b
                K+=L;X+=b*T
            error=loss+2*sqrt(m*max(0,loss))
            trace_norm=np.sum(np.abs(np.linalg.eigvalsh(X-K)))
            assert trace_norm<=error+1e-11
            for h in (1,max(1,m//2),m):
                Phi=np.linalg.eigvalsh(X)[-h:].mean()
                assert Phi<=1+error/h+1e-11
            count+=1
print(count,"complex compression leakage and Ky Fan stability checks")

# Verify whitening/normalization and sample the square-aspect Wishart edge.
# These are finite diagnostics, not tests of the all-subsets probabilistic claim.
for m in (12,24,48,96):
    Z=rand(m,m*m)/sqrt(m)
    S=Z@Z.conj().T/m
    lam,U=np.linalg.eigh(S)
    inv=(U*(1/np.sqrt(lam)))@U.conj().T
    P=inv@Z
    assert np.linalg.norm(P@P.conj().T/m-np.eye(m),2)<1e-11
    sig=[]
    for _ in range(12):
        A=Z[:,rng.choice(m*m,m,replace=False)]
        sig.append(np.linalg.eigvalsh(A@A.conj().T)[-1])
    assert 2.0<np.median(sig)<6.0
print("Four Gaussian whitening constructions; 48 square Wishart edge diagnostics")
