"""Exact finite-field cycle transfer vs independent Gaussian cut spectrum."""
from fractions import Fraction as Q
from random import Random
from verify_stabilizer_orbit_spectrum import exact_cut
import numpy as np

def U(p,k,l,lam):
    D=p*p;V=np.zeros((p,D,D),dtype=object)
    for x in range(p):
        for y in range(p):
            for z in range(p):
                v=p*int((k*x+l*z)%p==0)-1 if y==0 else -1
                V[(lam*y)%p,x*p+y,y*p+z]=v
    return V

def check(A,p,t,k):
    n=len(t);D=p*p
    P=np.zeros((p,D,D),dtype=object);P[0]=np.eye(D,dtype=object)
    for i in range(n):
        V=U(p,k[i-1],k[i],t[i]);Z=np.zeros(P.shape,dtype=object)
        for j in range(p):
            if not np.any(P[j]):continue
            for l in range(p):
                if np.any(V[l]):Z[(j+l)%p]+=P[j]@V[l]
        P=Z
    y=[int(np.trace(z)) for z in P]
    assert len(set(y[1:]))==1
    f=Q(y[0]-y[1],(2*p)**n)
    assert f==exact_cut(A,t,p)
    m=n//2;z=f*2**n-1-Q(p-2,p)**m
    assert z<=0 or z*z<=Q(4*(p-2)**2,p**m)
    assert 0<=f<=Q(p-1,2*p)**m/2**(n%2)

def schur(p):
    a=U(p,1,1,0)[0];b=U(p,1,p-1,0)[0];C=a@b
    R=C@C.T
    T=np.eye(p*p,dtype=object)
    for j in range(1,7):
        T=T@R
        want=p**(4*j)*(1+Q(p-2,p)**(2*j)+2*(p-2)*Q(1,p)**j)
        assert np.trace(T)==want,(p,j)
 
if __name__=='__main__':
    R=Random(1245789);c=0
    for p,m in [(2,9),(3,8),(5,7),(7,6)]:
        schur(p)
        for n in range(4,m+1):
            for _ in range(5):
                A=[[0]*n for i in range(n)]
                k=[R.randrange(1,p) for _ in range(n)]
                for i,j in enumerate(k):A[i][(i+1)%n]=A[(i+1)%n][i]=j
                check(A,p,[R.randrange(p) for _ in range(n)],k);c+=1
        print(p,c,flush=True)
