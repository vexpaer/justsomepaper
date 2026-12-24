from fractions import Fraction as F
from math import factorial, comb, isqrt
import json
from pathlib import Path
import numpy as np

# No floating point is used in any bound or comparison.
# NumPy int64 is used solely for the checked bounded integer grid.
S=10**8; Q=10**70; D=100; C=1000
MAXINT=2**63-1

def down(a,b,scale=Q): return a*b//scale
def ipow(a,k,scale=Q):
    acc=scale
    for _ in range(k): acc=down(acc,a,scale)
    return acc
def floorq(x): return (x.numerator*Q)//x.denominator
def ceilq(x): return -floorq(-x)
def exp_neg_bounds(x):
    # x>=0; split into m identical <=1 arguments. Alternating Taylor
    # lower (odd degree), upper (even degree) at a rational argument.
    m=max(1,-(-x.numerator//x.denominator))
    y=x/m
    lo=sum((-y)**i/F(factorial(i)) for i in range(62))
    hi=lo+y**62/F(factorial(62))
    assert 0<lo<=hi<=1
    L=floorq(lo); H=ceilq(hi)
    l=Q; h=Q
    for _ in range(m):
        l=l*L//Q; h=(h*H+Q-1)//Q
    return F(l,Q),F(h,Q)

def wigner(n,roots):
    p=[F((-1)**n)]
    for i in range(1,n+1): p.append(-p[-1]*F(2*(n-i+1),i*i))
    q=[F(0)]*(n+1)
    for i in reversed(range(n+1)): q[i]=-p[i]+((i+1)*q[i+1] if i<n else 0)
    assert q[0]==-1
    def horner(cs,x):
        z=F(0)
        for c in reversed(cs): z=z*x+c
        return z
    U=F((-1)**n)
    roots=[int(x) for x in roots]
    assert len(roots)==n and roots[0]>0 and all(x+1<y for x,y in zip(roots,roots[1:]))
    for i,k in enumerate(roots):
        a,b=F(k,Q),F(k+1,Q)
        assert (-1)**(n+i)*horner(p,a)>0 and (-1)**(n+i)*horner(p,b)<0
        low,high=map(sum,zip(*[sorted((c*a**j,c*b**j)) for j,c in enumerate(q)]))
        expL=exp_neg_bounds(b)[0]; expU=exp_neg_bounds(a)[1]
        U+=2*max((-1)**(n+i)*v*e for v in [low,high] for e in [expL,expU])
    return U

def lag_lower(l,alpha,j):
    # Evaluate l! L_l^alpha(u) on u=(2j+1+v)/D, |v|<=1.
    # Multiply by D^l so all Taylor polynomial coefficients are integers.
    coeff=[(-1)**k*comb(l+alpha,l-k)*(factorial(l)//factorial(k)) for k in range(l+1)]
    z=2*j+1
    a=[sum(coeff[k]*comb(k,i)*z**(k-i)*D**(l-k) for k in range(i,l+1))
       for i in range(l+1)]
    return max(0,abs(a[0])-sum(abs(v) for v in a[1:]))*Q//(D**l*factorial(l))

def radial(n):
    cut=max(20,2*n)
    E=Q
    exp_step=floorq(sum((-F(1,D))**i/F(factorial(i)) for i in range(12)))
    assert 0<exp_step<Q
    sqrt_hi=isqrt(factorial(n)*Q*Q)+1
    out=[]
    for j in range(cut*D):
       E=down(E,exp_step)
       r=isqrt(2*j*Q*Q//D)
       row=[]
       for l in range(n//2+1):
          alpha=n-2*l
          P=ipow(r,alpha)
          L=lag_lower(l,alpha,j)
          pref=factorial(n)//factorial(n-l)
          val=E*P*L*pref*S//(Q*Q*sqrt_hi*2**l)
          assert 0<=val and val*S<=MAXINT
          row.append(val)
       out.append(row)
    return np.array(out,dtype=np.int64)

def husimi(n):
    R=radial(n)
    best=None
    # z=1/c; on z in [k/C,(k+1)/C], a increases, t decreases.
    # Each radial contribution is normalized by sqrt(n!).
    for k in range(C):
        a=isqrt(S*S*(C+k)//(2*C))
        t=isqrt(S*S*(C*C-(k+1)**2)//(C*C))
        fac=np.array([down(ipow(a,n-2*l,S),ipow(t,l,S),S) for l in range(n//2+1)],dtype=np.int64)
        vals=(R*fac)//S
        m=vals.max(axis=1)
        assert int(m.max())*len(m)<=MAXINT
        I=int(m.sum())//D
        lower=F(I*I*C,S*S*(k+1))
        if best is None or lower<best[0]: best=(lower,k)
    return best

def run(n,roots):
    U=wigner(n,roots)
    L,k=husimi(n)
    # Use conservative milli-grid bounds.
    wu=-(-(U*1000).numerator//(U*1000).denominator)
    gl=(L*1000).numerator//(L*1000).denominator
    assert F(wu,1000)>=U and F(gl,1000)<=L
    return (n,wu,gl,k,gl>wu)
if __name__=='__main__':
    import sys
    roots=json.loads(Path(__file__).with_name("roots.json").read_text())
    lo=int(sys.argv[1]) if len(sys.argv)>1 else 8
    hi=int(sys.argv[2]) if len(sys.argv)>2 else 20
    for n in range(lo,hi+1):
        row=run(n,roots[str(n)])
        print(row,flush=True)
        assert row[-1]
    print('PASS',flush=True)
