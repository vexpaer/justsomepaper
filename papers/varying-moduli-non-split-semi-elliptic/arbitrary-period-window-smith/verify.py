"""Exact arbitrary-period window verification; no floating-point matrix arithmetic."""
from fractions import Fraction
from random import Random
from math import gcd,lcm,prod
from itertools import combinations
from bisect import bisect_left
from collections import Counter,deque
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy import ZZ
R=Random(2218); INF=float('inf')

def val(a,p):
    if not a:return INF
    a=Fraction(a);n=abs(a.numerator);d=a.denominator;v=0
    while n%p==0:n//=p;v+=1
    while d%p==0:d//=p;v-=1
    return v

def geom(c,k):
    if c==1:return k
    return (c**k-1)/(c-1)

def shift(ws):
    L=len(ws);A=sp.zeros(L)
    for i,w in enumerate(ws):A[(i+1)%L,i]=w
    return A

def geo(A,k):
    S=sp.zeros(A.rows);P=sp.eye(A.rows)
    for _ in range(k):S+=P;P=P*A
    return S

def smith(T,p):
    S=smith_normal_form(T,domain=ZZ)
    return [val(S[i,i],p) for i in range(T.rows)]

def make(a,b,C):
    L=len(a);return sp.diag(*a).row_join(sp.zeros(L)).col_join(C.row_join(sp.diag(*b)))

def parity(f):
    n=len(f);seen=set();cycles=0
    for i in range(n):
        if i in seen:continue
        cycles+=1;j=i
        while j not in seen:seen.add(j);j=f[j]
    return (-1)**(n-cycles)

def sparse_det(rows,n):
    # rows are dictionaries with column indices; matrix is square and
    # every column has <=2 surviving entries. Eliminate leaves and
    # evaluate each unpeeled alternating cycle with both terms.
    if not n:return Fraction(1)
    rr=[dict(row) for row in rows];cc=[set() for i in range(n)]
    for i,row in enumerate(rr):
        for j in row:cc[j].add(i)
    assert all(len(c)<=2 for c in cc)
    ar=set(range(n));ac=set(range(n));queue=deque()
    for i in range(n):
        if len(rr[i])<=1:queue.append((0,i))
        if len(cc[i])<=1:queue.append((1,i))
    f={};v=Fraction(1)
    while queue:
        side,k=queue.popleft()
        if side==0:
            if k not in ar or len(rr[k])>1:continue
            if not rr[k]:return Fraction(0)
            i=k;j=next(iter(rr[k]))
        else:
            if k not in ac or len(cc[k])>1:continue
            if not cc[k]:return Fraction(0)
            j=k;i=next(iter(cc[k]))
        f[i]=j;v*=rr[i][j]
        ar.remove(i);ac.remove(j)
        for col in list(rr[i]):
            cc[col].discard(i)
            if col in ac and len(cc[col])<=1:queue.append((1,col))
        for row in list(cc[j]):
            if row in ar:
                rr[row].pop(j)
                if len(rr[row])<=1:queue.append((0,row))
        rr[i].clear();cc[j].clear()
    # Residual graph 2-regular; choose a base alternating cycle matching.
    for i0 in range(n):
        if i0 not in ar:continue
        i=i0;j=min(rr[i]);base=Fraction(1);alt=Fraction(1);cycle=[]
        while True:
            cycle.append(i);f[i]=j;base*=rr[i][j]
            j_other=next(k for k in rr[i] if k!=j);alt*=rr[i][j_other]
            i_next=next(k for k in cc[j_other] if k!=i)
            if i_next==i0:break
            i=i_next;j=j_other
        v*=base+(-1)**(len(cycle)-1)*alt
        for i in cycle:ar.remove(i);ac.remove(f[i])
    assert len(f)==n and len(set(f.values()))==n
    return v*parity(f)

def minor(ws,ds,k,I,J):
    # Diagonal gauge and cyclic staircase; only two jumps per column.
    L=len(ws);q,s=divmod(k,L);c=prod(ws);g=geom(c,q);h=g+c**q
    if not I:return Fraction(1)
    U=[Fraction(1)]
    for w in ws[:-1]:U.append(U[-1]*w)
    n=len(I);top=[];rows=[{} for _ in I[1:]]
    for t,j in enumerate(J):
        i=I[0];top.append((c if i<j else 1)*(h if (i-j)%L<s else g))
        jumps=[(j,Fraction(1)),((j+s)%L,-c**(q+(j+s>=L)))] if s else [(j,(1-c)*g)]
        for pos,amount in jumps:
            place=bisect_left(I,pos)
            if 0<place<n:
                row=rows[place-1]
                row[t]=row.get(t,0)+amount
                if not row[t]:row.pop(t)
    det=Fraction(0)
    for j,x in enumerate(top):
        if x:
            square=[{z-(z>j):v for z,v in row.items() if z!=j} for row in rows]
            det+=(-1)**j*x*sparse_det(square,n-1)
    return det*prod(ds[i]*U[i] for i in I)/prod(U[j] for j in J)

def spectrum(ws,ds,k,a,b,p):
    L=len(ws);D=[INF]*(2*L+1);D[0]=0
    av=[val(x,p) for x in a];bv=[val(x,p) for x in b]
    for size in range(L+1):
        for I in combinations(range(L),size):
            for J in combinations(range(L),size):
                v=val(minor(ws,ds,k,I,J),p)
                if v==INF:continue
                w=sorted([av[j] for j in range(L) if j not in J]+[bv[i] for i in range(L) if i not in I])
                D[size]=min(D[size],v)
                for n,x in enumerate(w,1):
                    v+=x;D[size+n]=min(D[size+n],v)
    return [D[h+1]-D[h] for h in range(2*L)]

def integral_geometric():
    count=0
    for L in range(1,13):
        for k in range(1,37):
            for c in [-3,-2,-1,1,2,3,6]:
                ws=[1]*(L-1)+[c]
                if L>1 and c in (2,3,6) and k%4==0:ws[0]=c;ws[-1]=1
                F=geo(shift(ws),k);d=gcd(L,k);h=k//d
                pred=[1]*(L-d)+[abs(int(geom(Fraction(c),h)))]+[abs(c**h-1)]*(d-1)
                S=smith_normal_form(F,domain=ZZ);assert [abs(int(x)) for x in S.diagonal()]==pred,(L,k,c,pred,S)
                count+=1
    print('integral geometric Smith cases',count,flush=True)

def rational_minors():
    checks=0;cases=0;spec=0;zero=0;rankdef=0
    for case in range(90):
        L=2+case%5;k=1+R.randrange(3*L+1)
        ws=[Fraction(R.choice([-3,-2,-1,1,2,3]),R.choice([1,2,3])) for _ in range(L-1)]
        c=R.choice([Fraction(1),Fraction(-1),Fraction(2),Fraction(-3,2),Fraction(3,2)])
        ws+=[c/prod(ws)]
        F=geo(shift(ws),k)
        ds=[Fraction(lcm(*[int(x.q) for x in F.row(i)])*R.choice([-3,1,2,6,8])) for i in range(L)]
        C=sp.diag(*ds)*F;assert all(x.q==1 for x in C)
        a=[R.choice([1,2,3,4,8,9,12]) for i in range(L)]
        b=[R.choice([1,2,3,4,8,9,12]) for i in range(L)]
        T=make(a,b,C)
        d=gcd(L,k);h=k//d
        r=L if c not in (1,-1) or (c==-1 and h%2) else L-d+(c==1)
        assert C.rank()==r;rankdef+=r<L
        for n in range(L+1):
            for I in combinations(range(L),n):
                for J in combinations(range(L),n):
                    v=minor(ws,ds,k,I,J)
                    v0=Fraction(C.extract(I,J).det())
                    assert v==v0,(case,L,k,I,J,v,v0)
                    checks+=1;zero+=v==0
        for p in [2,3,5]:
            assert spectrum(ws,ds,k,a,b,p)==smith(T,p);spec+=1
        cases+=1
    print('rational weighted cases',cases,'rank-deficient',rankdef,'cross minors',checks,'zero minors',zero,'prime spectra',spec,flush=True)

def uniform_blocks():
    checks=0
    for case in range(200):
        L=1+case%10;k=1+R.randrange(4*L);p=R.choice([2,3,5])
        ws=[R.choice([x for x in [-7,-5,-3,-2,-1,1,2,3,5,7] if x%p]) for _ in range(L)]
        c=prod(ws);d=gcd(L,k);h=k//d
        amp,bet,gamma=[R.randrange(5) for _ in range(3)]
        a=[p**amp*R.choice([x for x in [1,2,3,5,7] if x%p]) for i in range(L)]
        b=[p**bet*R.choice([x for x in [1,2,3,5,7] if x%p]) for i in range(L)]
        D=[p**gamma*R.choice([x for x in [1,2,3,5,7] if x%p]) for i in range(L)]
        C=sp.diag(*D)*geo(shift(ws),k);T=make(a,b,C)
        exps=[0]*(L-d)+[val(geom(Fraction(c),h),p)]+[val(c**h-1,p)]*(d-1)
        pred=[]
        for e in exps:
            v=min(amp,bet,gamma+e);pred.extend((v,amp+bet-v))
        assert sorted(pred)==smith(T,p)
        checks+=1
    print('uniform local block Smith',checks,flush=True)

# Independent replay of actual sliding-window matrix, rather than merely coupling algebra.
def comp(k,s):return shift([1]*(k-1)+[s])
def window(X,Z,r):
    N=X.rows;n=r+2;I=sp.eye(n);U=sp.zeros(n);V=sp.zeros(n)
    for i in range(r):U[i,i+1]=1;V[i+1,i+2]=1
    return (sp.kronecker_product(I,X)+sp.kronecker_product(U,sp.eye(N)))*(sp.kronecker_product(I,Z)+sp.kronecker_product(V,sp.eye(N)))
def get_orbits(A):
    perm=[next(i for i in range(A.rows) if A[i,j]) for j in range(A.rows)];seen=set();out=[]
    for j in range(A.rows):
        if j in seen:continue
        o=[];k=j
        while k not in seen:seen.add(k);o.append(k);k=perm[k]
        assert k==j;out.append(o)
    return out
def local_mod(W,p,bound):
    M=p**(bound+1);n=W.rows
    rows={i:{j:int(W[i,j])%M for j in range(n) if W[i,j] and int(W[i,j])%M} for i in range(n)}
    out=[]
    while rows:
        best=None;vmin=INF
        for i,rr in rows.items():
            for j,a in rr.items():
                v=val(a,p)
                if v<vmin:best=(i,j,a);vmin=v
                if vmin==0:break
            if vmin==0:break
        assert best is not None
        i,j,a=best;pv=p**vmin;m=M//pv;u=pow(a//pv,-1,m);rr=rows.pop(i)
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
def actual():
    ncases=0;spec=0;cells=0;full=0
    for k,l,s,t in [(2,2,2,2),(2,2,2,-2),(2,3,2,8),(2,3,4,8),(2,3,2,3),(3,3,-2,2),(3,3,2,2),(2,3,4,2)]:
        X=sp.kronecker_product(comp(k,s),sp.eye(l));Z=sp.kronecker_product(sp.eye(k),comp(l,t));N=k*l;L=lcm(k,l);A=X*Z.inv();Y=X*Z
        for K in sorted({L-1,L+1,2*L-1}):
            r=K+2;DA=Y*X**r;DB=Y*Z**r;C0=Y*X**2*Z**(r-1)
            pa=[next(i for i in range(N) if DA[i,j]) for j in range(N)]
            pb=[next(i for i in range(N) if C0[i,j]) for j in range(N)]
            pc=[next(j for j in range(N) if DB[pb[i],j]) for i in range(N)]
            a=[DA[pa[i],i] for i in range(N)];b=[DB[pb[i],pc[i]] for i in range(N)]
            C=C0*geo(A,K);W=window(X,Z,r);cells+=W.rows**2
            form=smith_normal_form(W,domain=ZZ) if W.rows<=45 else None
            full+=form is not None
            for p in (2,3):
                F=[0]*(r*N)
                for o in get_orbits(A):
                    ws=[Fraction(A[o[(i+1)%len(o)],o[i]]) for i in range(len(o))]
                    ds=[Fraction(C0[pb[i],i]) for i in o]
                    for ii,i in enumerate(o):
                        for jj,j in enumerate(o):assert minor(ws,ds,K,(ii,),(jj,))==Fraction(C[pb[i],j])
                    F+=spectrum(ws,ds,K,[a[i] for i in o],[b[i] for i in o],p)
                bound=(r+2)*(val(s,p)*l+val(t,p)*k)
                assert sorted(F)==local_mod(W,p,bound),(k,l,s,t,r,p)
                if form is not None:assert sorted(F)==[val(x,p) for x in form.diagonal()]
                spec+=1
            ncases+=1
            print('actual window',k,l,s,t,r,W.rows,flush=True)
    print('actual partial-period windows',ncases,'entries',cells,'prime spectra',spec,'ordinary full Smith',full,flush=True)

def counterexample():
    X=sp.kronecker_product(comp(2,2),sp.eye(3))
    Z=sp.kronecker_product(sp.eye(2),comp(3,8))
    r=9; W=window(X,Z,r);Y=X*Z
    actual=Counter(smith(W,2));pred=Counter(smith(sp.diag(Y*X**r,Y*Z**r),2));pred[0]+=r*X.rows
    assert actual=={0:54,5:4,7:1,8:1,9:1,10:3,12:1,13:1},actual
    assert pred=={0:54,5:4,8:2,9:2,10:2,12:1,13:1},pred
    assert sum(k*v for k,v in actual.items())==sum(k*v for k,v in pred.items())==99
    print('66-row width-nine full integer counterexample',dict(sorted(actual.items())), 'vs',dict(sorted(pred.items())),flush=True)

if __name__=='__main__':
    integral_geometric();rational_minors();uniform_blocks();actual();counterexample()
