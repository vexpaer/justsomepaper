"""Interval proofs of unrestricted odd-rank joint-fidelity saturation."""
from rankseven_verify import Iv, Q, comb, factorial, solve, profile, S6a, S6b, S5
from itertools import product
import math
def exp_lo(x):
    return sum(x**j/factorial(j) for j in range(39))
def exp_hi(x):
    return exp_lo(x)+x**39/factorial(39)/(1-x/40)
def projector_moments(k):
    # Sparse entries of 4P, given as x+y sqrt(3).
    x={(0,0):4,(1,1):3,(2,2):3,(5,5):1,(6,6):1}
    y={(1,5):1,(5,1):1,(2,6):-1,(6,2):-1}
    ell=3 if k==5 else 4
    for i in ((3,4) if k==5 else (8,15,9,14)):x[i,i]=4
    A=[0]*(ell+1);B=A.copy()
    for tt in product(range(4),repeat=ell):
        a=b=0
        for i in range(2**ell):
            j=i;sg=1
            for z,t in enumerate(tt):
                bit=(i>>z)&1
                if t in (1,2):j^=1<<z
                if (t==2 and not bit) or (t==3 and bit):sg=-sg
            a+=sg*x.get((i,j),0);b+=sg*y.get((i,j),0)
        wt=sum(t!=0 for t in tt);A[wt]+=a*a+3*b*b;B[wt]+=2*a*b
    assert not any(B) and A[-1]==0 and A[0]==16*k*k and sum(A)==16*(2**ell)*k
    def kw(d,j):
        return sum((-1)**i*comb(j,i)*comb(ell-j,d-i) for i in range(max(0,d-(ell-j)),min(d,j)+1))
    return tuple(sum(Q(kw(d,j)*A[j],sum(A)) for j in range(ell+1)) for d in range(1,ell+1))

Z5,Z7=projector_moments(5),projector_moments(7)
assert Z5==(Q(9,5),Q(3,2),Q(7,10))
assert Z7==(Q(11,7),Q(27,14),Q(27,14),Q(4,7))
def verify(k,N,n=None):
    assert k in (5,7)
    L,U=(Q("1.6094379"),Q("1.6094380")) if k==5 else (Q("1.9459101"),Q("1.9459102"))
    assert exp_hi(L)<k<exp_lo(U)
    H=U/(1-U/(2*N))
    eps=H**2/N
    tau=Iv(0,eps)
    zseq=Z5 if k==5 else Z7
    ell=len(zseq)
    if n is not None:
        den=2**42
        j=math.floor(math.expm1(math.log(k)/n)*den)
        lo,hi=Q(j-2,den),Q(j+3,den)
        assert (1+lo)**n<k<(1+hi)**n
        tau=Iv(1-k*(1-lo)**n,1-k*(1-hi)**n)
        H=hi*n
        if k==5 and n==7:
            spin=Q(6,7)
            A1=(1+2*spin)**2+2
            A3=(1-2*spin)**2
            A2=15-A1-A3
            zseq=((75+A1-A2-3*A3)/40,(75-A1-A2+3*A3)/40,(25-A1+A2-A3)/40)
            tau=tau/(1-A3)
        assert 0<=tau.lo<tau.hi<1
        eps=tau.hi

    c=Q(2,k)
    J=18
    M={}
    for j in range(1,J+4):
        m=Iv(comb(N,j)*(L/N)**j,H**j/factorial(j))
        if n is not None:
            m=Iv(comb(n,j)*lo**j,comb(n,j)*hi**j) if j<=n else Iv(0)
        z=Iv(zseq[j-1]) if j<=ell else Iv(0)
        M[j]=(m-tau*z)/(1-tau)
    tail=H**(J+1)/factorial(J+1)/(1-H/(J+2))/(1-eps)/c
    if n is not None and n<=J:tail=0
    q={j:Iv(0,M[j].hi/c) for j in range(J+1,J+4)}
    W=Iv(1-tail,1)
    jmin=5 if k==5 else 7
    assert 2*H/(jmin+1)+H**2*2/((jmin+1)*(jmin+2))+H**3/((jmin+1)*(jmin+2)*(jmin+3))<1
    for j in range(J,jmin-1,-1):
        if n is not None and j>n:q[j]=Iv(0);continue
        v=(M[j]-2*c*q[j+1]-(c if k==5 else 2*c)*q[j+2]-(0 if k==5 else c*q[j+3]))/c
        q[j]=Iv(max(0,v.lo),v.hi)
        W=W-q[j]
    if k==5:
        x=(M[3]-c*q[5])/c;y=(M[4]-2*c*q[5]-c*q[6])/(2*c)
        w2=(x-W-2*y)/4
        weights=[W-y-w2,w2,y]
    else:
        target=[W,M[3]-2*c*(1-W),M[4]-c*q[7],M[5]-2*c*q[7]-c*q[8],M[6]-2*c*q[7]-2*c*q[8]-c*q[9]]
        choices=[S6a,S6b] if n!=5 else [S5]
        if n==5:target=target[:-1]
        vals=[]
        for seeds in choices:
            matrix=list(zip(*(profile(s,Iv(c),Iv(c),Iv(c),5 if n==5 else 6) for s in seeds)))
            v=solve(matrix,target)
            if v:vals.append(v)
        weights=max(vals,key=lambda x:min(v.lo for v in x))
    return min(w.lo for w in weights)

if __name__=="__main__":
    for k,N,n0 in ((5,100,7),(7,3000,34)):
        uniform=verify(k,N)
        assert uniform>0
        finite=min(verify(k,N,n) for n in range(n0,N))
        assert finite>0
        print("rank",k,"certified n >=",n0,"uniform/finite weights",float(uniform),float(finite),flush=True)

