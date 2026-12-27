from fractions import Fraction as Q
import random,numpy as np
from cograph_stationary_cut import contract,random_tree
def psd(A):
    A=A.copy()
    assert np.array_equal(A,A.T)
    for k in range(len(A)):
        a=A[k,k]
        if a<0:return False
        if a==0:
            if any(A[k,k+1:]):return False
        else:
            z=A[k+1:,k]; A[k+1:,k+1:]-=np.outer(z,z)/a
    return True
def treecheck(d,N,trials):
    rnd=random.Random(1209+d)
    D=d*d
    ids=np.arange(D).reshape(d,d)
    F=np.eye(D,dtype=object)[ids.T.ravel()].astype(object)
    H=np.eye(D,dtype=object)
    plus=(H+F)*Q(1,2);minus=(H-F)*Q(1,2)
    beta=Q(d-1,2*d)
    J=[i*d+i for i in range(d)]
    def rot():
        M=np.eye(d,dtype=object)
        for k in range(d):
            i,j=rnd.sample(range(d),2)
            s=rnd.choice([1,-1])
            a,b=Q(3,5),Q(s*4,5)
            M[i,:],M[j,:]=a*M[i,:]+b*M[j,:],-b*M[i,:]+a*M[j,:]
        return np.kron(M,M)
    odd=0; mixed=0
    def run(n):
        nonlocal odd,mixed
        if n==1:return minus
        a=rnd.randrange(1,n);b=n-a
        L,R=run(a),run(b)
        U,V=rot(),rot(); L,R=U.T@L@U,V.T@R@V
        W=L*R  # J^{⊗2} embeds ij as ij⊗ij across child bundles.
        if n%2:
            odd+=1
            A,B=(L,R) if a%2 else (R,L)
            A0=minus*beta**((a if a%2 else b)//2)
            T=A0*B
            normcap=max(T[i*d+j,i*d+j]*2 for i in range(d) for j in range(i))
            assert psd(T-W) and psd(normcap*minus-T)
            assert psd(beta**(n//2)*minus-W)
            mixed+=1
        elif a%2 and b%2:
            C=plus.copy()
            for k in J:C[k,k]=0
            assert psd(Q(1,2)*beta**(n//2-1)*C-W)
        return W
    for n in range(1,N+1):
        for _ in range(trials):run(n)
    return odd,mixed
def verify_offdiagonal_partial_transpose(d):
    D=d*d
    ids=np.arange(D).reshape(d,d)
    F=np.eye(D,dtype=object)[ids.T.ravel()]
    Dgl=np.diag([int(i==j) for i in range(d) for j in range(d)]).astype(object)
    E=(np.eye(D,dtype=object)+F)*Q(1,2)-Dgl
    G=E.reshape(d,d,d,d).transpose(0,3,2,1).reshape(D,D)
    v=np.eye(d,dtype=object).ravel()
    Bell=np.outer(v,v)*Q(1,d)
    assert np.array_equal(G,(np.eye(D,dtype=object)+d*Bell)*Q(1,2)-Dgl)
    H=(np.eye(D,dtype=object)+(d-2)*Bell)*Q(1,2)
    assert np.array_equal(H@H,G@G) and psd(H-G) and psd(H+G)
if __name__=='__main__':
    for d in (2,3,4):
        verify_offdiagonal_partial_transpose(d)
        print(d,treecheck(d,11,7),flush=True)
    rng=random.Random(20261209)
    for p in [3,5,7,11]:
        for n in (2,4,6,8,10,12,14,20,40,80,160):
            for j in range(50):
                t=random_tree(n,rng)
                val=sum(contract(t,p).values())
                assert 0<=val<=(2-Q(2,p))**(n//2)
        print('cotree exact cut-rank bound independently passed',p,flush=True)
