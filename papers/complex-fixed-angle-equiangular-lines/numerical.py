# Optional exploratory floating-point mode checks (requires numpy and scipy).
import numpy as np
from scipy.linalg import hadamard,eigh
from scipy.sparse.linalg import eigsh, LinearOperator
import os
def walsh(M,A):
    if M==1:return np.ones((1,1))
    a=np.array([[j&1,(j>>1)&1] for j in range(M)])
    return 1-2*((a@A@a.T)%2)
def test(k,t,N,h):
    M=8 if k%2==0 else 4
    L=M*N; q=h-1
    a=-t/(k-1) if k%2 else (2-t)/(k-2)
    b=np.sqrt(max(0,-2*a-a*a)); ar=np.array([t]+[a+1j*b if 2*j<k else -2 if 2*j==k else a-1j*b for j in range(1,k)])
    lam=np.fft.fft(ar).real
    poly={4:7,8:11}[M]
    def mul(a,b):
        z=0
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a&M:a^=poly
        return z
    def W(o):
        return np.array([[(-1)**((mul(1<<o,a)&b).bit_count()%2) for b in range(M)] for a in range(M)])
    xy=np.outer(np.arange(N),np.arange(N))
    bj=np.zeros((k,L,L),complex)
    for j in range(1,(k+1)//2):
        U=np.kron(W(j-1),np.exp(2j*np.pi*9**(j-1)*xy/N))/np.sqrt(L)
        bj[j]=np.sqrt(lam[j]*lam[-j])*U
        bj[-j]=bj[j].conj()
    if k%2==0:
        bj[k//2]=lam[k//2]*np.kron(W(k//2-1),hadamard(N))/np.sqrt(L)
    B=np.fft.ifft(bj,axis=0).real
    x=B**2/h
    ss=np.sqrt(1-x)
    F=-x/(1+ss)
    # remove constant second moment without catastrophic cancellation
    E0=np.mean(-x*x/(2*(1+ss)**2),axis=0)
    E=E0-E0.mean()
    err=np.linalg.norm(E,ord=2)
    eps=max(err*1.05,1e-30)
    mean=1+F.mean()
    if mean>1-eps or mean<0: return ('center_fail',eps,mean)
    # stably compute sine/cos from eps
    cm=-k*eps/2
    sin=np.sqrt(-cm*(2+cm))
    sig=hadamard(L).astype(float); np.fill_diagonal(sig,0)
    J=np.ones((L,L))-np.eye(L)
    fj=np.fft.fft(F,axis=0)
    vals=[]
    for j in range(1,k):
        th=2*np.pi*j/k
        S=q*(2*sin*np.sin(th)*sig+2*cm*np.cos(th)*J)
        X=q*fj[j]-1j*bj[j]/np.sqrt(h)
        def mv(z):
            z1,z2=z[:L],z[L:]
            return np.r_[lam[j]*z1+S@z1+X@z2,lam[-j]*z2+S@z2+X.conj().T@z1]
        mat=LinearOperator((2*L,2*L),matvec=mv,dtype=np.complex128)
        ev=eigsh(mat,k=1,which='SA',return_eigenvectors=False,tol=1e-7)[0]
        vals.append(ev)
    print(k,t,M,N,h,"epsilon",eps,"eigen",min(vals), "cluster_min",min(lam[1:]),flush=True)
    return min(vals)
for k,t,N in [(6,9,128),(6,9,256),(6,10,256)]:
    test(k,t,N,4096)
