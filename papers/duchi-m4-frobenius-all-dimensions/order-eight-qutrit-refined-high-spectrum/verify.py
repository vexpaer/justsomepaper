from fractions import Fraction as F
from math import isqrt, prod
from functools import lru_cache

def root(k,t,r):
    v=F(1)
    for j in range(0,t-1,2):
        q=k-j
        x=min(r,q)
        v*=min(r*x-x*x/q, x*min(r,q-1))
    if t%2:
        v*=min(r,k-t+1)
    return v

def coefficient(n,A):
    r=F(n,3)-1; B=n-A
    K=sum(root(k-1,l,r)*root(n-l-2,6-l,r)
          for k in (A,B) for l in range(min(k,7)))
    kmin=min(n-A-1,B-1)
    gamma=F(kmin-2,kmin-1)/r
    return K,gamma

SQ=10**10
def sqrt_bounds(x):
    assert x>=0
    f=isqrt(x.numerator*SQ**2//x.denominator)
    return F(f,SQ), F(f+1,SQ)

def certificate(n,A,tau,group,den=100000):
    B=n-A; m=F(n,3); r=m-1
    d=abs(m-A)
    vmin=F(2*n+1,9*n) if n%3 else F(0)
    Vcap=2*tau-vmin
    # Error sums e and e+d. Selected group's offset = d if it has larger error.
    da=max(F(0),F(A)-m); db=max(F(0),m-A)
    assert da+db==d
    emax=Vcap-d/2  # total epsilon <=2 Vcap
    assert emax>=0 and emax+max(da,db)<F(1,2)
    dg=da if group==0 else db
    do=db if group==0 else da
    k=A if group==0 else B
    assert (n%3==0 and 2*Vcap<1) or (n%3!=0 and 2*Vcap<F(2,3))
    Wmax=F(0); worst=None; boxes=0; rejected=0
    for i in range((emax*den).__ceil__()):
        l=F(i,den); u=min(emax,F(i+1,den))
        el,eu=l+dg,u+dg
        ol=l+do
        # Sum of variance terms in both blocks: >= E(1-E)+O(1-O).
        if el*(1-el)+ol*(1-ol)>Vcap:
            rejected+=1; continue
        N=Vcap-ol*(1-ol)
        if N<0:
            rejected+=1; continue
        z=max(el/k,1-N/el if el else F(0))
        if z>eu:
            rejected+=1; continue
        lower=sqrt_bounds(z*(1-z))[0]
        upper=sqrt_bounds((k-1)*(eu-z))[1]
        norm=max(F(0),lower-upper)
        EA=u+da
        W=m*A-(A-EA)**2-EA**2/2-2*norm**2
        if W>Wmax: Wmax=W; worst=(l,u)
        boxes+=1
    K,gamma=coefficient(n,A)
    assert 2*gamma*Wmax<A*B
    noncross=F(368 if B==8 else 0)
    cap={10:F(5197,5000),11:F(7443,5000),12:F(2316,1250)}[n]
    assert Wmax<=cap
    S=noncross+K*(cap-gamma*cap**2/(A*B))
    target=F(prod(range(n-7,n+1)),3**7)
    print(n, 'tau',tau,'vmin',vmin,'W',float(Wmax),'K',float(K),'gamma',gamma,'S',float(S),'target',float(target),'boxes',boxes,'rejected',rejected,'worst',worst)
    print('  Wmax exact:',Wmax,'K exact:',K,'S exact:',S)
    assert S<target
    return S

if __name__=='__main__':
    for n,A,tau,group in [(10,3,F(19,80),1),(11,4,F(533,2000),0),(12,4,F(189,1000),0)]:
        certificate(n,A,tau,group)
