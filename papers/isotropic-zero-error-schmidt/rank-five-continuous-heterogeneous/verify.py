"""All acceptance arithmetic is exact; no floating point solver/dependency used."""
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import json
import sympy as sp
ROOT=Path(__file__).parent
CERT=json.loads((ROOT/'boxcert.json').read_text())
D4=json.loads((ROOT/'factors4.json').read_text())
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
    d=D4 if n==4 else D56[str(n)]; L=1<<n; cols=[]
    for factor in d['factors']:
        X=sp.Matrix(factor);assert X.shape==(L,5)
        G=X.T*X; det=int(G.det());assert det>0
        if n==4:P=X*X.T
        else:
            P=X*G.adjugate()*X.T
            assert P*P==det*P and sp.trace(P)==5*det
        R=pauli_partial_moments(P,n)
        if n>4:assert sum(R)==5
        orb=sorted(set(tuple(R[sum(1<<p[i] for i in range(n) if U>>i&1)] for U in range(L)) for p in permutations(range(n))))
        cols+=orb if n==4 else [x[:-1] for x in orb]
    return cols
def check(n):
    L=1<<n;data=CERT[str(n)]; M=data['cols']; e=Q(data['radius'])
    cols=columns(n); m=len(cols[0]);assert len(cols)==M and m==(L if n==4 else L-1)
    piv=data['pivots'];assert len(set(piv))==m
    C=[[cols[j][i] for j in piv] for i in range(m)]
    U=[[Q(x,data['inverse_den']) for x in row] for row in data['inverse_num']]
    assert len(U)==m and all(len(row)==m for row in U)
    err=max(sum(abs((1 if i==j else 0)-sum(U[i][k]*C[k][j] for k in range(m))) for j in range(m)) for i in range(m))
    assert err<Q(1,2)
    K=2*max(sum(abs(x) for x in row) for row in U)
    if n==4:lo=hi=2*Q(D4['fidelity'])-1
    else:
        lo,hi=Q(0),Q(1)
        for _ in range(160):
            q=(lo+hi)/2
            if (1+q)**n<5:lo=q
            else:hi=q
        assert (1+lo)**n<5<(1+hi)**n
    assert 0<lo-2*e and hi+2*e<1
    rowsum=[sum(c[i] for c in cols) for i in range(m)]
    maxres=Q(0); minslack=None
    assert len(data['corners'])==n+1
    for p,case in enumerate(data['corners']):
        f=Q(case['floor']);assert f>0
        ext={int(j):Q(x) for j,x in case['extra']}
        assert len(ext)==len(case['extra']) and all(0<=j<M and x>=0 for j,x in ext.items())
        # exact interval for each target corner moment, retaining all masks except the full one when n>4
        res=Q(0)
        for i in range(m):
            plus=(i & ((1<<p)-1)).bit_count(); minus=i.bit_count()-plus
            low=(lo+2*e)**plus*(lo-2*e)**minus
            high=(hi+2*e)**plus*(hi-2*e)**minus
            v=f*rowsum[i]+sum(x*cols[j][i] for j,x in ext.items())
            res=max(res,abs(low-v),abs(high-v))
        maxres=max(maxres,res); slack=f-K*res
        assert slack>0,(n,p,float(f),float(K*res))
        minslack=slack if minslack is None else min(minslack,slack)
    # Every tuple in cube has Bell fidelity strictly > rank-four bound.
    assert (1+lo-2*e)**n>4
    # All fidelities dominate the separate, exactly certified factor-width-five separation points
    prior={4:Q(7473,10000),5:Q(6898,10000),6:Q(65382,100000)}[n]
    assert (1+lo)/2-e>prior
    if n==4:assert (1+hi+2*e)**n<5
    print('n',n,'radius',e,'cols',M,'rows',m,'corners',n+1,'Neumann err',float(err),'inverse bound',float(K),'max residual',float(maxres),'min corrected weight>',float(minslack),flush=True)
for n in [4,5,6]:check(n)
print('All exact projector/Gram and Pauli-moment checks, 18 representative corners (112 total corners) passed.')

# Stronger rational equal lower point, using the same five rank-five Gram factors.
m4=[]
for factor in D4['factors']:
    X=sp.Matrix(factor);R=pauli_partial_moments(X*X.T,4)
    m4.append([sum(R[U] for U in range(16) if U.bit_count()==j)/__import__('math').comb(4,j) for j in range(5)])
r=2*Q(74736312,10**8)-1
B=sp.Matrix(m4).T
w=B.inv()*sp.Matrix([sp.Rational(r**j) for j in range(5)])
assert B*w==sp.Matrix([sp.Rational(r**j) for j in range(5)]) and all(v>0 for v in w) and sum(w)==1
assert (1+r)**4>4 and (1+r+2*Q(311271,10**9))**4>5
print('n4 sharper equal lower',Q(74736312,10**8),'minimum positive weight',float(min(w)),flush=True)

# Exact continuum along the Bell boundary for one distinguished coordinate.
from math import comb
BC=json.loads((ROOT/'bernstein.json').read_text())
def rows(n):
    return [(s,k) for s in range(2) for k in range(n) if not(s==1 and k==n-1)]
def symcols(n):
    out=[];L=1<<n
    for factor in D56[str(n)]['factors']:
        X=sp.Matrix(factor);G=X.T*X;det=int(G.det());assert det>0
        P=X*G.adjugate()*X.T;assert P*P==det*P and sp.trace(P)==5*det
        R=pauli_partial_moments(P,n);assert sum(R)==5
        for h in range(n):
            out.append([sum(R[U] for U in range(L) if ((U>>h)&1)==s and U.bit_count()==s+k)/comb(n-1,k) for s,k in rows(n)])
    return out
def bernstein_targets(n,lo,hi):
    t=sp.symbols('t');x=sp.Rational(2*lo-1)+2*sp.Rational(hi-lo)*t;H=(1+x)**(n-1);deg=2*(n-1)
    polys=[sp.Poly(sp.expand(x**k*(H if s==0 else 5-H)),t) for s,k in rows(n)]
    out=[]
    for j in range(deg+1):
        c=[sum(Q(poly.nth(i))*Q(comb(j,i),comb(deg,i)) for i in range(j+1)) for poly in polys]
        assert c[0]>0
        out.append([v/c[0] for v in c])
    return out
def check_bernstein(n):
    data=BC[str(n)];cols=symcols(n);M=data['cols'];m=2*n-1
    assert len(cols)==M and all(len(c)==m for c in cols)
    piv=data['pivots'];assert len(set(piv))==m
    C=[[cols[j][i] for j in piv] for i in range(m)]
    U=[[Q(x,data['inverse_den']) for x in row] for row in data['inverse_num']]
    assert len(U)==m and all(len(row)==m for row in U)
    err=max(sum(abs((1 if i==j else 0)-sum(U[i][k]*C[k][j] for k in range(m))) for j in range(m)) for i in range(m))
    assert err<Q(1,2)
    K=2*max(sum(abs(x) for x in row) for row in U)
    count=0;slack=None;maxres=Q(0)
    last=None
    for it in data['intervals']:
        lo,hi=Q(it['lo']),Q(it['hi']);assert lo<hi and (last is None or lo==last);last=hi
        assert Q(1,4)<lo<hi<1 and Q(1,4)<Q(5,2**n)/hi**(n-1)<=Q(5,2**n)/lo**(n-1)<1
        targets=bernstein_targets(n,lo,hi);assert len(targets)==len(it['weights'])==2*n-1
        for t,w in zip(targets,it['weights']):
            w=list(map(Q,w));assert len(w)==M and min(w)>0
            res=max(abs(t[i]-sum(c[i]*v for c,v in zip(cols,w))) for i in range(m));maxres=max(maxres,res)
            gap=min(w)-K*res;assert gap>0,(n,count,float(gap))
            slack=gap if slack is None else min(slack,gap);count+=1
    print('n',n,'Bernstein interval',data['intervals'][0]['lo'],data['intervals'][-1]['hi'],'cols',M,'rows',m,'coefficients',count,'Neumann err',float(err),'inverse bound',float(K),'max residual',float(maxres),'min corrected weight>',float(slack),flush=True)
for n in [5,6]:check_bernstein(n)
print('All normalized Bernstein coefficient certificates passed, hence continuous one-outlier Bell boundary intervals.')
