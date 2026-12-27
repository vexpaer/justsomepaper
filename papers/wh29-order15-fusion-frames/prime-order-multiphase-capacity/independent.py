"""Independent rational/cyclotomic audit of selected R297--301 certificates."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from math import gcd,isqrt
import sympy as S
import importlib.util
def load(n):
    spec=importlib.util.spec_from_file_location('v'+str(n),'v'+str(n)+'.py')
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
x=S.Symbol('x'); z=S.Symbol('z'); u=S.Symbol('u')
polys={5:x*x+x-1,7:x**3+x*x-2*x-1,11:x**5+x**4-4*x**3-3*x*x+3*x+1}
def field(p):
    P=polys[p]
    def red(a):return S.rem(S.expand(a),P,x)
    def mul(a,b):return red(a[0]*b[1]+a[1]*b[0]+x*a[0]*b[0]),red(a[1]*b[1]-a[0]*b[0])
    F=(1,0); I=(0,1); Pk=I; Qk=(0,0); ts=[]
    for k in range(1,(p+1)//2):
        Qk=(red(Qk[0]+Pk[0]),red(Qk[1]+Pk[1]));Pk=mul(Pk,F)
        v=mul(Qk,(1,1));w=(Pk[0],red(Pk[1]+1))
        t=red(w[0]*S.invert(v[0],P,x)) if v[0]!=0 else red(w[1]*S.invert(v[1],P,x))
        assert (red(t*v[0]),red(t*v[1]))==w
        assert abs(int(S.resultant(P,t,x)))==1
        ts.append(t)
    return P,ts
def mul(A,B):
    C=defaultdict(Q)
    for a,c in A.items():
        for b,d in B.items(): C[tuple(i+j for i,j in zip(a,b))]+=c*d
    return {a:c for a,c in C.items() if c}
def add_scaled(R,A,c):
    for a,v in A.items(): R[a]+=v*c
def sos(c):
    D=c.get('D',c.get('K')); ds=c['denom_c']; q=c['q_num'];r=c['r_num']
    M={(0,):Q(c['c_num'][0],ds)}
    for k in range(1,D+1):M[(k,)]=M[(-k,)]=Q(c['c_num'][k],2*ds)
    def gram(v):
        V={(k,):Q(a,2*ds) for k,a in enumerate(v)}
        return mul(V,{(-k[0],):a for k,a in V.items()})
    A=defaultdict(Q,M);add_scaled(A,gram(r),-1)
    B=defaultdict(Q,mul(M,M));B[(0,)]-=Q(1,2); B[(1,)]-=Q(1,4);B[(-1,)]-=Q(1,4);add_scaled(B,gram(q),-1)
    margins=[R[(0,)]-sum(abs(a) for k,a in R.items() if k!=(0,)) for R in (A,B)]
    assert min(margins)>0
    return M
def fourier(p,c):
    n=(p-1)//2
    if p==5:
        M=sos(c);return {(k[0]+j[0],k[0]-j[0]):a*b for k,a in M.items() for j,b in M.items() if a*b}
    X={}
    for i in range(n):
        for t in [-1,1]:
            a=[0]*n;a[i]=t;X[tuple(a)]=Q(1,2*n)
    X2=mul(X,X);one={(0,)*n:Q(1)}
    if c is None:
        lam=Q(10**6,3162278);R=defaultdict(Q);add_scaled(R,one,lam/2);add_scaled(R,X2,1/(2*lam));return R
    sos(c);poly=S.Poly(sum(Q(v,c['denom_c'])*S.chebyshevt(2*j,u) for j,v in enumerate(c['c_num'])),u)
    R=defaultdict(Q);power=one
    for j in range(poly.degree()//2+1):
        add_scaled(R,power,Q(poly.nth(2*j)));power=mul(power,X2)
    return R
def admitted(n,p):
    return prodint(q**a for q,a in S.factorint(abs(n)).items() if q%p in (1,p-1))
def prodint(it):
    r=1
    for x in it:r*=x
    return r
def bound(p,R):
    P,t=field(p);r=len(t);zero=(0,)*r; c0=R[zero];a=b=Q(0);count=0
    sp=Q({5:2236068,7:2645752,11:3316625}[p],10**6)
    assert sp*sp>p
    for m,c in R.items():
        if m==zero or not c:continue
        N=int(S.resultant(P,sum(i*j for i,j in zip(m,t)),x));assert N
        w=admitted(N,p);a+=abs(c)*w;b+=abs(c)*w*(p if N%p==0 else sp);count+=1
    def b0(A):return ((1-Q(1,A))/(c0+a/A))**2
    def b1(A):return p*((1-sp/A)/(c0+b/A))**2
    return count,c0,a,b,b0,b1,1/c0**2,p/c0**2
results={}
for p,n in [(5,299),(7,300),(11,301)]:
    d=load(n)
    certs=d.CERTS if p!=11 else {1:None,3:d.CERT_D3}
    for k,c in certs.items():
        ret=bound(p,fourier(p,c));results[p,k]=ret
        cnt,c0,a,b,b0,b1,l0,l1=ret
        print(p,k,cnt,'I=',str(c0),'S=',float(a),float(b),'at1024=',float(b0(1024)),float(b1(1024)),'lim=',float(l0),float(l1),flush=True)
assert results[5,2][4](11)>Q(309,100)
assert results[5,12][4](3653)>6 and results[5,12][5](8533)>30
assert results[7,2][4](13)>Q(306,100) and results[7,2][5](91)>Q(344,10)
assert results[7,8][4](2717)>8 and results[7,8][5](135971)>60
assert results[11,1][4](23)>Q(639,100) and results[11,1][5](253)>Q(955,10)
assert results[11,3][4](17309)>12 and results[11,3][5](47099)>130
print('independent polynomial/norm certificates PASS')
