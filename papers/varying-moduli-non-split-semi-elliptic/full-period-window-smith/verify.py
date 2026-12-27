"""Exact full-period Smith tests (no floating point)."""
from fractions import Fraction
from random import Random
from math import lcm
from itertools import combinations
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy import ZZ
R=Random(1718)
INF=float('inf')

def val(a,p):
    if not a:return INF
    a=Fraction(a); n=abs(a.numerator); d=a.denominator; v=0
    while n%p==0:n//=p;v+=1
    while d%p==0:d//=p;v-=1
    return v

def smith(T,p):
    S=smith_normal_form(T,domain=ZZ)
    return [val(S[i,i],p) for i in range(T.rows)]

def prefix(xs):
    out=[0]
    for x in sorted(xs):out.append(out[-1]+x)
    return out

def cycle_dp(edge,vertex,L):
    # edge e connects vertices e and e+1, cyclic. Edge weight plus optional
    # either or both endpoint diagonal weights. Counts: edges, decorations.
    V=2*L; ans={}
    def upd(d,k,v):
        d[k]=min(d.get(k,INF),v)
    def opts(e):
        a,b=vertex[e],vertex[(e+1)%V]
        return [edge[e],edge[e]+min(a,b),edge[e]+a+b]
    for close in [False,True]:
        D={(0,0,0):0} if not close else {(1,d,0):w for d,w in enumerate(opts(V-1))}
        for e in range(V-1):
            E={}
            for (m,d,prev),w in D.items():
                upd(E,(m,d,0),w)
                if not prev and not(close and e in (0,V-2)) and m+1<L:
                    for k,w0 in enumerate(opts(e)):upd(E,(m+1,d+k,1),w+w0)
            D=E
        for (m,d,prev),w in D.items():
            upd(ans,(m,d),w)
    return ans

def formula(a,b,C,p):
    L=len(a); av=[val(x,p) for x in a]; bv=[val(x,p) for x in b]
    D=prefix(av+bv); rank=C.rank()
    if rank==0: pass
    elif rank==1:
        for i in range(L):
            for j in range(L):
                v=val(C[i,j],p)
                if v==INF:continue
                S=prefix([av[x] for x in range(L) if x!=j]+[bv[x] for x in range(L) if x!=i])
                for k,x in enumerate(S):D[1+k]=min(D[1+k],v+x)
    else:
        assert rank==L and L>=2
        J=C.inv(); delta=val(C.det(),p)
        edge=[]; vertex=[]
        for i in range(L):
            vertex.extend([av[i],bv[i]])
            edge.extend([val(J[i,i],p),val(J[(i+1)%L,i],p)])
        assert all(x!=INF for x in edge)
        assert sum(x!=0 for x in J)==2*L
        for (m,d),w in cycle_dp(edge,vertex,L).items():
            assert m<L
            h=L-m+d
            D[h]=min(D[h],delta+w)
    return [D[i+1]-D[i] for i in range(2*L)]

def make(a,b,C):
    L=len(a)
    return sp.diag(*a).row_join(sp.zeros(L)).col_join(C.row_join(sp.diag(*b)))

def shift(ws):
    L=len(ws); A=sp.zeros(L)
    for i,w in enumerate(ws):A[(i+1)%L,i]=w
    return A

def geo(A,q):
    S=sp.zeros(A.rows); P=sp.eye(A.rows)
    for _ in range(q):S+=P;P=P*A
    return S

def brute_minors(T,p):
    D=[0]; n=T.rows
    for k in range(1,n+1):
        D.append(min(val(T.extract(I,J).det(),p) for I in combinations(range(n),k) for J in combinations(range(n),k)))
    return [D[k+1]-D[k] for k in range(n)]

def synthetic():
    counts=[0,0,0]; checks=0; minors=0
    for case in range(125):
        L=2+case%7; q=1+case%4
        ws=[sp.Rational(R.choice([-3,-2,-1,1,2,3]),R.choice([1,2,3])) for _ in range(L-1)]
        target=R.choice([1,-1,2,-2,sp.Rational(2,3),sp.Rational(-3,2)])
        ws+=[target/sp.prod(ws)]
        A=shift(ws); assert A**L==target*sp.eye(L)
        S=geo(A,q*L)
        d=[]
        for i in range(L):
            d.append(lcm(*[int(x.q) for x in S.row(i)])*R.choice([-12,-6,-2,1,4,9]))
        C=sp.diag(*d)*S; assert all(x.q==1 for x in C)
        a=[R.choice([-1,2,3,4,6,8,12,18]) for _ in range(L)]
        b=[R.choice([-1,2,3,4,6,8,12,18]) for _ in range(L)]
        T=make(a,b,C); rank=C.rank(); counts[0 if rank==0 else 1 if rank==1 else 2]+=1
        for p in [2,3,5]:
            expected=formula(a,b,C,p); actual=smith(T,p)
            assert expected==actual,(case,p,expected,actual)
            checks+=1
            if L<=3 and p==2:
                assert expected==brute_minors(T,p)
                minors+=sum(len(list(combinations(range(2*L),h)))**2 for h in range(1,2*L+1))
    print("synthetic rank 0,1,full:",counts,"prime spectra",checks,"enumerated minors",minors)

def comp(k,s):
    return shift([1]*(k-1)+[s])

def window(X,Z,r):
    N=X.rows; n=r+2
    I=sp.eye(n); U=sp.zeros(n); V=sp.zeros(n)
    for i in range(r):U[i,i+1]=1; V[i+1,i+2]=1
    return (sp.kronecker_product(I,X)+sp.kronecker_product(U,sp.eye(N)))*(sp.kronecker_product(I,Z)+sp.kronecker_product(V,sp.eye(N)))

def get_orbits(A):
    N=A.rows; perm=[next(i for i in range(N) if A[i,j]) for j in range(N)]
    seen=set();out=[]
    for j in range(N):
        if j in seen:continue
        orbit=[];k=j
        while k not in seen:
            seen.add(k);orbit.append(k);k=perm[k]
        assert k==j;out.append(orbit)
    return out

def local_mod(W,p,bound):
    """Independent sparse local Smith elimination modulo p^(bound+1)."""
    M=p**(bound+1); n=W.rows
    rows={i:{j:int(W[i,j])%M for j in range(n) if W[i,j] and int(W[i,j])%M} for i in range(n)}
    out=[]
    while rows:
        best=None; vmin=INF
        for i,rr in rows.items():
            for j,a in rr.items():
                v=val(a,p)
                if v<vmin:best=(i,j,a);vmin=v
                if vmin==0:break
            if vmin==0:break
        assert best is not None
        i,j,a=best; pv=p**vmin; m=M//pv
        u=pow(a//pv,-1,m); rr=rows.pop(i)
        for k,rk in rows.items():
            b=rk.pop(j,0)
            if not b:continue
            assert b%pv==0
            f=(b//pv*u)%m
            for z,w in rr.items():
                if z==j:continue
                t=(rk.get(z,0)-f*w)%M
                if t:rk[z]=t
                else:rk.pop(z,None)
        out.append(vmin)
    assert sum(out)==bound
    return out

def companion():
    ncases=0; cells=0; checks=0; maxn=0; full=0
    for k,l,s,t in [(2,2,2,2),(2,2,2,-2),(2,2,2,3),(2,3,2,4),(2,3,2,8),(2,3,4,8),(2,3,2,3),(3,3,-2,2),(3,3,2,2),(3,4,2,3),(2,4,3,2)]:
        X=sp.kronecker_product(comp(k,s),sp.eye(l)); Z=sp.kronecker_product(sp.eye(k),comp(l,t)); N=k*l
        A=X*Z.inv(); L=lcm(k,l)
        for q in (1,2):
            r=2+q*L
            Y=X*Z
            DA=Y*X**r; DB=Y*Z**r; C0=Y*X**2*Z**(r-1)
            pa=[next(i for i in range(N) if DA[i,j]) for j in range(N)]
            pb=[next(i for i in range(N) if C0[i,j]) for j in range(N)]
            pc=[next(j for j in range(N) if DB[pb[i],j]) for i in range(N)]
            C=(C0*geo(A,q*L)).extract(pb,list(range(N)))
            a=[DA[pa[i],i] for i in range(N)]; b=[DB[pb[i],pc[i]] for i in range(N)]
            orbits=get_orbits(A); assert all(len(o)==L for o in orbits)
            W=window(X,Z,r); form=smith_normal_form(W,domain=ZZ) if W.rows<=32 or (k,l,s,t,r)==(2,3,2,8,8) else None
            if form is not None:full+=1
            maxn=max(maxn,W.rows); cells+=W.rows**2
            for p in (2,3):
                F=[0]*(r*N)
                for o in orbits:
                    F+=formula([a[i] for i in o],[b[i] for i in o],C.extract(o,o),p)
                bound=(r+2)*(val(s,p)*l+val(t,p)*k)
                assert sorted(F)==local_mod(W,p,bound),(k,l,s,t,r,p)
                if form is not None:assert sorted(F)==[val(form[i,i],p) for i in range(W.rows)]
                checks+=1
            ncases+=1
            print("window passed",k,l,s,t,r,W.rows,flush=True)
    print("actual width products",ncases,"matrix entries",cells,"prime spectra",checks,"largest matrix",maxn,"full integer Smith",full)

def counterexample():
    X=sp.kronecker_product(comp(2,2),sp.eye(3))
    Z=sp.kronecker_product(sp.eye(2),comp(3,8))
    r=8; W=window(X,Z,r)
    from collections import Counter
    actual=Counter(val(x,2) for x in smith_normal_form(W,domain=ZZ).diagonal())
    pred=Counter(val(x,2) for x in smith_normal_form(sp.diag(X*Z*X**r,X*Z*Z**r),domain=ZZ).diagonal())
    pred[0]+=r*X.rows
    assert actual=={0:48,4:2,5:2,7:2,9:2,10:4}
    assert pred=={0:48,4:2,5:2,7:1,8:1,9:3,10:3}
    assert sum(k*v for k,v in actual.items())==sum(k*v for k,v in pred.items())==90
    print("explicit width-8 full integer Smith counterexample",dict(sorted(actual.items())),"vs",dict(sorted(pred.items())))

if __name__=='__main__':
    synthetic();companion();counterexample()
