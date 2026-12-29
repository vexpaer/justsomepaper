"""Supporting exact cyclic-sign checks and numerical contraction replay.
Analytic existence and rank are proved separately; floats are not proof.
"""
import numpy as np
from itertools import product
from fractions import Fraction as Q
rng=np.random.default_rng(20261229)
exact=0
for n in range(3,18,2):
    m=(n-1)//2
    # Exhaust all signs; check integer Fourier convolution expectation.
    total=np.zeros(n,dtype=np.int64)
    for e in product([-1,1],repeat=m):
        s=np.array([0,*e,*[-x for x in e[::-1]]],dtype=np.int64)
        assert np.all(s[1:]==-s[:0:-1])
        for k in range(n):
            c=-sum(int(s[l])*int(s[(k-l)%n]) for l in range(n))
            if k==0: assert c==n-1
            else: assert abs(c)<=n-2
            total[k]+=c; exact+=1
    assert total[0]==(n-1)*(2**m)
    assert np.all(total[1:]==-2**m)
    exact+=n
# exact t<1 strict row cap, asymptotic t=1 polynomial sign rational comparison
for d in range(2,300):
    for a in range(1,d):
        t=Q(a,d)
        assert t*(t+1)/2<1
        exact+=1
for W in map(Q,range(6,5000)):
    # p(s)<(6W-14)/(2W-5)-4<0, as s=W-delta
    assert (6*W-14)/(2*W-5)<4
    exact+=1
print("exact checks",exact)
count=0
failed=[]
high_cosine_success=0
short_vector_success=0
worst=0.
eps=0.
for n in [31,63,101,127,255,511,1001,2047,4095,8191]:
    for t in [.05,.2,.5,.9,.99,1.,1.2,2.,4.,8.]:
        for _ in range(8):
            e=rng.choice([-1.,1.],(n-1)//2)
            s=np.r_[0.,e,-e[::-1]]
            j=np.fft.ifft(1j*s).real
            assert np.max(abs(np.fft.fft(j)-1j*s))<1e-12
            a0=np.ones(n); a0[0]=1+t
            a=a0.copy()
            for it in range(1000):
                b=np.fft.ifft(np.fft.fft(a)*1j*s).real
                if np.max(abs(b))>=1: break
                nxt=np.sqrt(1-b*b); nxt[0]=1+t
                if np.max(abs(nxt-a))<2e-14:
                    a=nxt; break
                a=nxt
            else: failed.append((n,t,"iterations")); continue
            if np.max(abs(b))>=1: failed.append((n,t,"domain")); continue
            eig=np.fft.fft(a).real
            if np.min(eig)<=0: failed.append((n,t,"nonpositive")); continue
            b=np.fft.ifft(np.fft.fft(a)*1j*s).real
            g=a+1j*b
            ge=np.fft.fft(g)
            assert np.max(abs(ge.imag))<1e-9
            assert np.min(ge.real)>-1e-8
            assert np.count_nonzero(ge.real>1e-8)==(n+1)//2
            err=np.max(abs(abs(g[1:])-1))
            assert err<1e-10
            if t<1:
                center_sq=ge.real[0]/n
                assert center_sq>1, (n,t,center_sq)
                assert 1/center_sq<1
                assert abs(np.sqrt(center_sq)*np.sqrt(1/center_sq)-1)<1e-15
                short_vector_success+=1
            count+=1; high_cosine_success+=int(t<1); worst=max(worst,err)
            eps=max(eps,float(np.max(abs(ge.real-eig*(1-s)))))
print("successful numeric instances",count,"max overlap error",worst,"max rank-eigenvalue error",eps)

from collections import Counter
print("short-vector extension successes",short_vector_success)
print("high-cosine successes",high_cosine_success,"failed trials",len(failed),"failure types",dict(Counter(x[2] for x in failed)))
print("failure parameters",sorted(Counter((x[0],x[1]) for x in failed).items()))
