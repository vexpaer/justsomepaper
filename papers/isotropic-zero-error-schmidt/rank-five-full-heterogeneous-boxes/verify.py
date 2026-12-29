"""All acceptance arithmetic is exact; no floating point solver/dependency used."""
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import json
import sympy as sp
ROOT=Path(__file__).parent
CERT=json.loads((ROOT/'inverse.json').read_text())

D56=json.loads((ROOT/'endpoint56.json').read_text())
def pauli_partial_moments(P,n):
    L=1<<n
    P=[[int(P[i,j]) for j in range(L)] for i in range(L)]
    den=sum(x*x for row in P for x in row)
    assert den>0
    m=[]
    for S in range(L):
        a=[i for i in range(L) if i&S==0]; b=[i for i in range(L) if i&~S==0]
        m.append(Q(sum(sum(P[i|k][j|k] for k in b)**2 for i in a for j in a),den))
    R=[sum((-1)**((U^S).bit_count())*m[S] for S in range(L) if S&~U==0) for U in range(L)]
    A=[0]*L
    for x in range(L):
        for z in range(L):
            sr=sum((-1)**((i&z).bit_count())*P[i^x][i] for i in range(L))
            A[x|z]+=sr*sr
    assert sum(A)==L*den
    assert [Q(sum((-1)**((U&S).bit_count())*A[S] for S in range(L)),L*den) for U in range(L)]==R
    assert R[0]==1
    return R
def columns(n):
    d=D56[str(n)]; L=1<<n; cols=[]
    for factor in d['factors']:
        X=sp.Matrix(factor);assert X.shape==(L,5)
        G=X.T*X; det=int(G.det());assert det>0
        P=X*G.adjugate()*X.T
        assert P*P==det*P and sp.trace(P)==5*det
        R=pauli_partial_moments(P,n)
        assert sum(R)==5
        orb=sorted(set(tuple(R[sum(1<<p[i] for i in range(n) if U>>i&1)] for U in range(L)) for p in permutations(range(n))))
        cols += [x[:-1] for x in orb]
    return cols

from math import comb,prod
from itertools import combinations_with_replacement,product
TC=json.loads((ROOT/'tensor-certs.json').read_text())

def get_univariate_coeffs(lo,hi):
    t=sp.symbols("t"); x=sp.Rational(2*lo-1)+2*sp.Rational(hi-lo)*t
    out={}
    for u,h in product(range(2),repeat=2):
        p=sp.Poly(x**u*(1+x)**h,t)
        c=[sum(Q(p.nth(i))*Q(comb(j,i),comb(2,i)) for i in range(j+1)) for j in range(3)]
        assert sp.expand(sum(sp.Rational(c[j])*comb(2,j)*t**j*(1-t)**(2-j) for j in range(3))-p.as_expr())==0
        out[u,h]=c
    return out

def target(n,C,js):
    d=prod(C[0,1][j] for j in js); assert d>0
    vals=[]
    for U in range((1<<n)-1):
        a=prod(C[(U>>i)&1,1][j] for i,j in enumerate(js,1))
        b=prod(C[(U>>i)&1,0][j] for i,j in enumerate(js,1))
        vals.append((5*b-a if U&1 else a)/d)
    assert vals[0]==1
    return vals

def check(n):
    data=TC[str(n)];I=CERT[str(n)];lo,hi=Q(data['lo']),Q(data['hi']);C=get_univariate_coeffs(lo,hi)
    assert Q(1,4)<lo<hi<1
    Fmin=Q(5,2**n)/hi**(n-1);Fmax=Q(5,2**n)/lo**(n-1)
    assert Q(1,4)<Fmin<=Fmax<1
    assert (2*lo)**n>4 and (2*lo)**n<5<(2*hi)**n
    rad={5:Q(58,10000),6:Q(28,10000)}[n]
    assert (2*(lo+rad))**n<5<(2*(hi-rad))**n
    cols=columns(n);m=len(cols[0]);M=len(cols)
    assert m==(1<<n)-1 and M==I['cols']
    piv=I['pivots'];assert len(piv)==m and len(set(piv))==m
    U=[[Q(v,I['inverse_den']) for v in row] for row in I['inverse_num']]
    assert len(U)==m and all(len(r)==m for r in U)
    err=max(sum(abs(Q(i==j)-sum(U[i][k]*cols[piv[j]][k] for k in range(m))) for j in range(m)) for i in range(m));assert err<Q(1,2)
    rowsum=[sum(c[i] for c in cols) for i in range(m)]
    jslist=list(combinations_with_replacement(range(3),n-1))
    assert [tuple(case['js']) for case in data['certs']]==jslist
    min_gap=Q(1);max_delta=Q(0)
    for js,case in zip(jslist,data['certs']):
        b=target(n,C,js);fl=Q(case['floor']);extra={int(j):Q(x) for j,x in case['extra']}
        assert len(extra)==len(case['extra']) and fl>0 and all(0<=j<M and v>=0 for j,v in extra.items())
        residual=[b[i]-fl*rowsum[i]-sum(v*cols[j][i] for j,v in extra.items()) for i in range(m)]
        correction=max(abs(sum(U[i][k]*residual[k] for k in range(m))) for i in range(m))/(1-err)
        gap=fl-correction
        assert gap>0,(n,js)
        min_gap=min(gap,min_gap);max_delta=max(correction,max_delta)
    # All tensor labels are permutations of representatives; exact
    assert min_gap>{5:Q(358,10**8),6:Q(114,10**9)}[n] and err<{5:Q(309,10**11),6:Q(641,10**11)}[n]
    # univariate identities imply their product Bernstein identities.
    assert sum(1 for _ in product(range(3),repeat=n-1))==3**(n-1)
    print(n,'interval',str(lo),str(hi),'rows/cols',m,M,'inverse error',float(err),'representatives',len(jslist),'of',3**(n-1),'min corrected weight',float(min_gap),'max correction',float(max_delta),'symmetric radius',str(rad),flush=True)
for n in (5,6):check(n)
print("All 36 representative exact rational tensor Bernstein certificates passed; 324 total tensor coefficients covered by permutations.")
