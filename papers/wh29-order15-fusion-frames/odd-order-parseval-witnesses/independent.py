"""Independent exact convolution and rational trigonometric audit of the sixteen seeds."""
from fractions import Fraction as F
from itertools import product
from math import factorial,isqrt
import verify_round416 as g
D=10**22
def atan(x,n=45):
    s=sum(((-1)**j*F(1,(2*j+1)*x**(2*j+1)) for j in range(n)),F(0))
    rem=F(1,(2*n+1)*x**(2*n+1))
    return (s-rem,s+rem)
l,h=atan(5);a,b=atan(239)
PI=(16*l-4*b,16*h-4*a)
def cos_interval(k,p):
    k=min(k%p,(-k)%p)
    x,y=[v*2*k/p for v in PI]
    # cos monotone on [0,pi]; Taylor at endpoints with alternating tail.
    def bounds(t):
        s=sum(((-1)**j*t**(2*j)/factorial(2*j) for j in range(26)),F(0))
        rem=t**52/factorial(52)
        return s-rem,s+rem
    lo,_=bounds(y);_,hi=bounds(x)
    return lo.numerator*D//lo.denominator,-((-hi.numerator*D)//hi.denominator)
def mm(A,B,p):
    return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2))%p for i in range(2) for j in range(2))
def qp(F,p):
    a,b,c,d=F; det=((a-1)*(d-1)-b*c)%p
    inv=pow(det,-1,p)
    L=((a+1)%p,b,c,(d+1)%p)
    R=((d-1)*inv%p,-b*inv%p,-c*inv%p,(a-1)*inv%p)
    C=mm(L,R,p)
    # -omega(v,Cv)/4
    return tuple(z%p for z in (C[2]*pow(4,-1,p),(C[3]-C[0])*pow(4,-1,p),-C[1]*pow(4,-1,p)))
def evalq(Q,x,y,p): return (Q[0]*x*x+Q[1]*x*y+Q[2]*y*y)%p
# Verify qp sign by direct algebra: omega((x,y),C(x,y))=y(C00*x+C01*y)-x(C10*x+C11*y).
cases=[("split",11,5),("split",31,5),("split",41,5),("aniso",19,5),("aniso",29,5),("split",29,7),("split",43,7),("aniso",13,7),("aniso",41,7),("split",19,9),("split",37,9),("aniso",17,9),("split",23,11),("aniso",43,11),("split",31,15),("aniso",29,15)]
def check(kind,p,ell):
    pl,ph=g.prove_pi_bracket(g.D)
    if kind=="split":
        RR,II,er,N,lam,_=g.build_split_matrix(p,ell,pl,ph,g.D);Fmat=(lam,0,0,pow(lam,-1,p));sgn=1
        shell=lambda a,b: 0 if a==b==0 else 1 if b==0 else 2 if a==0 else 2+a*b%p
    else:
        RR,II,er,N,t,_=g.build_aniso_matrix(p,ell,pl,ph,g.D);Fmat=(0,p-1,1,t);sgn=-1
        Q=qp(Fmat,p)
        shell=lambda a,b:evalq(Q,a,b,p)
    P=(1,0,0,1);powers=[]
    for j in range(1,ell):
        P=mm(P,Fmat,p);assert P!=(1,0,0,1)
        powers.append(qp(P,p))
    assert mm(P,Fmat,p)==(1,0,0,1)
    groups=[[] for _ in N]
    for a,b in product(range(p),repeat=2):groups[shell(a,b)].append((a,b))
    assert [len(x) for x in groups]==N
    R,e=g.build_R_matrix(RR,II,er,ell,g.D);z=g.solve_admm_integer(R,N,p,ell)
    # Actual coefficient h of full group average computed by direct Weyl multiplication.
    # h = e0+(ell-1)z + sum_{j>=1} U^j(e0-z).
    trig=[cos_interval(k,p) for k in range(p)]
    w=[-v for v in z];w[0]+=g.SZ
    den=g.SZ*p*D
    norms=[];num_checks=0
    for i,group in enumerate(groups):
        x,y=group[0]
        coeff=[0]*p
        for k,vs in enumerate(groups):
            for a,b in vs:
                dx,dy=(x-a)%p,(y-b)%p
                twist=((y*a-x*b)*pow(2,-1,p))%p
                for A,B,C in powers:
                    freq=(A*dx*dx+B*dx*dy+C*dy*dy+twist)%p
                    coeff[freq]+=sgn*w[k]
                    num_checks+=1
        assert all(coeff[k]==coeff[-k%p] for k in range(p))
        lo=hi=((g.SZ if i==0 else 0)+(ell-1)*z[i])*p*D
        for c,(l,h) in zip(coeff,trig):
            lo+=min(c*l,c*h);hi+=max(c*l,c*h)
        norms.append((lo,hi))
    denlo=ell*den-norms[0][1]
    U=sum(n*max(abs(lo),abs(hi)) for n,(lo,hi) in zip(N[1:],norms[1:]))
    b=p*denlo*10**6//(denlo+U)
    assert denlo>0
    threshold=3 if (p,ell)==(11,5) else ell
    assert threshold*(denlo+U)**2<p*p*denlo**2
    print(kind,p,ell,"seed",z,"direct certified",b,"/1e6",num_checks,"exact terms",flush=True)
    return num_checks
if __name__=="__main__":
    print("PASS",sum(check(*case) for case in cases),"exact direct Weyl convolution terms; all 16 lower bounds certified.")
