from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
from math import prod
from random import Random
import numpy as np
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
def loc(id,p):
    P=p*p;D,u=divmod(id,P);return (D%p+p*(u%p),D//p+p*(u//p))
def crt(x,y,P,Q):return (x+P*((y-x)*pow(P,-1,Q)%Q))%(P*Q)

def valuation(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return p**e

def local_profile(C,p):
    R=Counter()
    for n,c in C.items():R[valuation(n,p)]+=c
    return R

def expected_snf(C,primes):
    lists=[]
    for p in primes:
        a=local_profile(C,p);lists.append([x for x,c in sorted(a.items()) for _ in range(c)])
    return Counter(prod(a) for a in zip(*lists))

def eliminate_sparse(rows,localvars,xvars,row):
    # Actual row operations via column incidence. All pivots must be literal units.
    cols={}
    for i,r in enumerate(rows):
        for k in r:cols.setdefault(k,set()).add(i)
    alive=set(range(len(rows)));pivots=0
    for k in localvars:
        j=next(i for i in cols[k] if abs(rows[i][k])==1)
        r=rows[j];c=r[k]
        for i in list(cols[k]-{j}):
            target=rows[i];m=target[k]*c
            for v,a in r.items():
                old=target.get(v,0);new=old-m*a
                if new:
                    target[v]=new
                    if not old:cols.setdefault(v,set()).add(i)
                else:
                    if old:cols[v].remove(i)
                    target.pop(v,None)
        for v in r:cols[v].remove(j)
        alive.remove(j);pivots+=1
    assert len(alive)==1
    r=rows[alive.pop()];got=[r.get(v,0) for v in xvars]
    assert got==row or got==[-a for a in row]
    assert set(r)<=set(xvars)
    return pivots


def replay(p,q,M,h=1,selected=None):
    P=p*p;Q=q*q;n=M.shape[0]
    assert n<=P and n*h<=Q and h<=P-1
    counts=Counter()
    for j in range(h):
        for s in (range(n) if selected is None else selected):
            F0=j*n+s;row=[int(x) for x in (M[s,:].toarray()[0] if hasattr(M[s,:], "toarray") else M[s,:])]
            rels=[];seen=set()
            localvars=[('L',i) for i in range(n)]+[('Y',i) for i in range(1,n)]
            xvars=[('X',i) for i in range(n)]
            for i,a in enumerate(row):
                for u,v in [(i,j if a==1 else P-1),((i+1)%n,j if a==-1 else P-1)]:
                    x=i*P+v;y=F0*Q+u
                    assert (x,y) not in seen;seen.add((x,y))
                    xx=loc(x,p);yy=loc(y,q);xy=tuple(crt(a,b,P,Q) for a,b in zip(xx,yy))
                    assert tuple(z%P for z in xy)==xx and tuple(z%Q for z in xy)==yy
                    D=xy[0]%p+p*(xy[1]%p);F1=xy[0]%q+q*(xy[1]%q)
                    assert D==i and F1==F0
                    z={('L',D):-1}
                    if u:z[('Y',u)]=1
                    if v==j:z[('X',D)]=1
                    rels.append(z);counts['points']+=1
            counts['pivots']+=eliminate_sparse(rels,localvars,xvars,row);counts['rows']+=1
    assert counts['points']==counts['pivots']+counts['rows']
    return counts

def gf4(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return z

def mat_star(C,m,mul):
    L=len(C);N=L*L
    X=[]
    for s in [None]+list(range(m-1)):
        lines=[[None]*L for _ in range(L)]
        for x,y in product(range(L),repeat=2):
            line,t=(x,y) if s is None else (y^mul(s,x),x)
            lines[line][t]=x*L+y
        A=np.zeros((N,N),dtype=np.int64)
        for line in lines:A[np.ix_(line,line)]=C
        X.append(A)
    e=int((X[0]@X[0])[0,0])
    assert abs(e)>1
    for A in X:assert np.array_equal(A@A,e*np.eye(N,dtype=np.int64))
    M=np.zeros(((m+1)*N,(m+1)*N),dtype=np.int64)
    M[:N,:N]=np.eye(N,dtype=np.int64)
    for i,A in enumerate(X):M[:N,(i+1)*N:(i+2)*N]=A;M[(i+1)*N:(i+2)*N,:N]=A
    for i,j in product(range(m),repeat=2):
        if i!=j:M[(i+1)*N:(i+2)*N,(j+1)*N:(j+2)*N]=X[i]@X[j]
    assert abs(M).max()==1
    assert np.array_equal(M[N:,N:]-M[N:,:N]@M[:N,N:],-e*np.eye(m*N,dtype=np.int64))
    return M,Counter({1:N,abs(e):m*N})

def low(C):
    n=len(C);e=int((C@C)[0,0]);assert np.array_equal(C@C,e*np.eye(n,dtype=np.int64))
    Z=np.zeros((n,n),dtype=np.int64);M=np.block([[-C,Z],[np.eye(n,dtype=np.int64),-C]])
    return M,Counter({1:n,abs(e):n})

def snf(M):
    S=smith_normal_form(Matrix(M.tolist()),domain=ZZ)
    return Counter(abs(int(S[i,i])) for i in range(S.rows))

def vp(a,p):
    r=1
    while a%p==0:r*=p;a//=p
    return r

def tprof(P,Q):
    return Counter({a*b:c*d for a,c in P.items() for b,d in Q.items()})

def primary(P,p):
    R=Counter()
    for k,v in P.items():R[vp(k,p)]+=v
    return R

H=np.array([[1,1],[1,-1]],dtype=np.int64)
C=np.array([[0,1,1,1],[-1,0,1,-1],[-1,-1,0,1],[-1,1,-1,0]],dtype=np.int64)
A,pa=mat_star(H,2,lambda x,y:x&y);B,pb=mat_star(C,2,gf4)
L,pl=low(H);T,pt=low(C)
for M,P in [(A,pa),(B,pb),(L,pl),(T,pt)]:assert snf(M)==P
X=np.kron(A,T);Y=np.kron(L,B)
PX=tprof(pa,pt);PY=tprof(pl,pb)
assert abs(X).max()==abs(Y).max()==1
# Integral Smith forms: invariant factors across independent primes align, so compare each prime separately.
for M,P in [(X,PX),(Y,PY)]:
    V=snf(M)
    for p in [2,3]:assert primary(V,p)==primary(P,p)
    assert all(a in (1,2,3,6) for a in V)
Z=np.zeros((len(X)+len(Y),len(X)+len(Y)),dtype=np.int64)
Z[:len(X),:len(X)]=X;Z[len(X):,len(X):]=Y
for p in (2,3):
    v=primary(PX+PY,p);print('synchronized direct-sum prime',p,'units',v[1],'nonunits',v[p])
assert primary(PX+PY,2)[2]==160 and primary(PX+PY,3)[3]==176
# Actual selected row replay applies the same signed rows on a valid grid; group labels in proof are disjoint.
print('CRT',replay(17,293,Z,1,[0,1,11,12,47,95,96,97,111,143,191,287]))

# Actual multiple-group replay uses disjoint left labels and disjoint right leaf intervals,
# while deliberately reusing the right block indices. Verify global point disjointness.
P,Q=17**2,293**2
globalpoints=set();ct=Counter()
offset=0
for M in [X,Y]:
    n=len(M);assert (P-1)*n<=Q and offset+n<=P
    for j in range(2):
        for irow in (0,1,n-1):
            r=[int(v) for v in M[irow]]
            F0=j*n+irow
            rows=[];lv=[('L',offset+i) for i in range(n)]+[('Y',offset+i) for i in range(1,n)]
            xv=[('X',offset+i) for i in range(n)]
            for i,a in enumerate(r):
                D=offset+i
                for uloc,v in [(i,j if a==1 else P-1),((i+1)%n,j if a==-1 else P-1)]:
                    u=offset+uloc
                    x=D*P+v;y=F0*Q+u
                    assert (x,y) not in globalpoints;globalpoints.add((x,y))
                    xx=loc(x,17);yy=loc(y,293);xy=tuple(crt(a,b,P,Q) for a,b in zip(xx,yy))
                    assert tuple(z%P for z in xy)==xx and tuple(z%Q for z in xy)==yy
                    assert xy[0]%17+17*(xy[1]%17)==D and xy[0]%293+293*(xy[1]%293)==F0
                    rel={('L',D):-1}
                    if uloc:rel['Y',u]=1
                    if v==j:rel['X',D]=1
                    rows.append(rel);ct['points']+=1
            ct['pivots']+=eliminate_sparse(rows,lv,xv,r);ct['rows']+=1
    offset+=n
assert len(globalpoints)==ct['points']==ct['pivots']+ct['rows']
print('disjoint-leaf mixed groups CRT',ct)

# Exhaustive equal-scale support equality using exact fractional dot products.
def greedy(c,t):
    J=len(c);k=t.numerator//t.denominator;a=t-k
    u=([F(1)]*k+[min(a,F(1,2)),max(a-F(1,2),0)]+[F(0)]*J)[:J]
    return sum(x*y for x,y in zip(sorted([max(v,0) for v in c],reverse=True),u))
def support(c,lam):
    J=len(c);best=F(0)
    for mask in range(1<<J):
        fixed=[i for i in range(J) if mask>>i&1]
        cap=F(1,2)-sum(lam[i] for i in fixed)
        if cap<0:continue
        v=sum(c[i] for i in fixed)
        for i in sorted([i for i in range(J) if i not in fixed and c[i]>0],key=lambda i:c[i]/lam[i],reverse=True):
            d=min(F(1,2),cap/lam[i]);cap-=lam[i]*d;v+=c[i]*d
        best=max(best,v)
    return best
checks=0
for J in range(1,6):
    for q in range(1,7):
        for r in range(1,2*q+1):
            t=F(r,q);lam=[1/(2*t)]*J
            for c in product([-2,0,1,3],repeat=J):
                c=list(map(F,c))
                assert support(c,lam)==greedy(c,t)
                checks+=1
print('equal scale exact support comparisons',checks)

# Independently enumerate vertices with low coordinates at 0 or 1/2 except one partial.
rng=Random(1218);checks=0
for _ in range(240):
    J=rng.randrange(2,6);lam=[F(rng.randrange(1,13),12) for i in range(J)];c=[F(rng.randrange(-3,8)) for i in range(J)]
    best=F(0)
    for z in product([F(0),F(1,2),F(1)],repeat=J):
        C=F(1,2)-sum(x*y for x,y in zip(z,lam))
        if C<0:continue
        v=sum(x*y for x,y in zip(z,c));best=max(best,v)
        for i in range(J):
            if z[i]==0:best=max(best,v+c[i]*min(F(1,2),C/lam[i]))
    assert support(c,lam)==best;checks+=1
print('unequal scale independent vertex comparisons',checks)

# Exact integer exponent synchronization: e is a multiple of b/2, so both module choices give e.
checks=0
for b in (2,4,8,16,32,64):
    for e in range(b//2,1000,b//2):
        dL=2+2*e//b;dH=e+2
        assert (b//2)*(dL-2)==dH-2==e
        for m in range(1,b//2+1):
            # determinant order exponent for size-normalized low rank; compare exactly.
            assert F(m,b)*e==F(m*(dL-2),2)
            checks+=1
print('synchronization integer checks',checks,'ALL PASS')
