#!/usr/bin/env python3
"""Exact block-product, primary Smith-profile, and actual Tate-grid replay checks."""
from itertools import product
from collections import Counter
from fractions import Fraction
from math import prod
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

def projective(l,d):
    return [(0,)*j+(1,)+w for j in range(d) for w in product(range(l),repeat=d-j-1)]

def coeff(l,d):
    a=[1]
    for _ in range(d):
        b=[0]*(len(a)+l-1)
        for i,x in enumerate(a):
            for j in range(l):b[i+j]+=x
        a=b
    return a

def profile(l,d,t):
    k=(l**d-l)//(l-1);m=t//2;shift=m*(d-2)
    a=Counter({1:(t-1)*k})
    if t%2:
        c=coeff(l,d)
        for s in range(1,d):a[l**(shift+d-1-s)]+=c[(l-1)*s]
    else:a[l**shift]+=k
    return +a

def design(l,d):
    points=projective(l,d);planes=list(reversed(points))
    A=Matrix([[int(sum(x*y for x,y in zip(p,h))%l==0) for p in points] for h in planes])
    v=A.rows;k=v-1; B=Matrix(k,k,lambda i,j:A[i,j]-A[i,k]);C=Matrix(k,k,lambda i,j:A[j,i]-A[k,i])
    mu=l**(d-2)
    assert B*C==mu*Matrix.eye(k) and C*B==mu*Matrix.eye(k)
    assert set(B).union(C)<={-1,0,1}
    return B,C

def chain(l,d,t):
    B,C=design(l,d);k=B.rows;n=t*k;T=Matrix.zeros(n)
    for j in range(t):
        T[j*k:(j+1)*k,j*k:(j+1)*k]=B if j%2==0 else C
        if j<t-1:T[j*k:(j+1)*k,(j+1)*k:(j+2)*k]=Matrix.eye(k)
    # Direct unit-column substitution, independent of using a symbolic Schur complement.
    P=Matrix.eye(k)
    for j in range(t):P=-(T[j*k:(j+1)*k,j*k:(j+1)*k]*P)
    mu=l**((t//2)*(d-2))
    assert P==((-1)**t)*mu*(B if t%2 else Matrix.eye(k))
    return T

def local_smith(A,p,K):
    mod=p**K;A=[[int(x)%mod for x in r] for r in A.tolist()];out=Counter();e=0
    while A:
        n=len(A)
        pos=next(((i,j) for i in range(n) for j in range(n) if A[i][j]%p),None)
        if pos is None:
            assert mod>p and all(x%p==0 for r in A for x in r)
            A=[[x//p for x in r] for r in A];mod//=p;e+=1;continue
        i,j=pos;A[0],A[i]=A[i],A[0]
        for r in A:r[0],r[j]=r[j],r[0]
        inv=pow(A[0][0],-1,mod);base=A[0]
        A=[[(r[k]-r[0]*inv*base[k])%mod for k in range(1,n)] for r in A[1:]]
        out[p**e]+=1
    return out

def loc(id,p):
    P=p*p;D,u=divmod(id,P);return (D%p+p*(u%p),D//p+p*(u//p))
def crt(x,y,P,Q):return (x+P*((y-x)*pow(P,-1,Q)%Q))%(P*Q)

from sympy import kronecker_product
from itertools import combinations

def tensor(spec):
    A=Matrix([[1]]);C=Counter({1:1})
    for l,d,t in spec:
        B=chain(l,d,t);A=kronecker_product(A,B)
        D=profile(l,d,t);E=Counter()
        for a,i in C.items():
            for b,j in D.items():E[a*b]+=i*j
        C=E
    assert sum(C.values())==A.rows and set(A)<={0,1,-1}
    return A,C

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

def replay(p,q,groups,h):
    P=p*p;Q=q*q;h=min(h,P-1);start=0;data=[];expected=Counter();counts=Counter()
    for spec in groups:
        M,C=tensor(spec);n=M.rows;data.append((start,n,[[int(x) for x in r] for r in M.tolist()]));start+=n
        for l in set(t[0] for t in spec):
            for a,c in local_profile(C,l).items():
                if a>1:expected[(l,a)]+=c*h
    K=max(n for _,n,_ in data);assert start<=P and K*h<=Q
    for j in range(h):
        for s in range(K):
            F=j*K+s;off=0;seen=set()
            for start,n,M in data:
                if s>=n:continue
                row=M[s];rels=[];localvars=[('L',start+i) for i in range(n)]+[('Y',off+i) for i in range(1,n)];xvars=[('X',start+i) for i in range(n)]
                for i,a in enumerate(row):
                    for u,v in [(off+i,j if a==1 else P-1),(off+(i+1)%n,j if a==-1 else P-1)]:
                        x=(start+i)*P+v;y=F*Q+u
                        assert (x,y) not in seen;seen.add((x,y))
                        xx=loc(x,p);yy=loc(y,q);xy=tuple(crt(a,b,P,Q) for a,b in zip(xx,yy))
                        assert tuple(z%P for z in xy)==xx and tuple(z%Q for z in xy)==yy
                        D=(xy[0]%p)+p*(xy[1]%p);F0=(xy[0]%q)+q*(xy[1]%q)
                        assert D==start+i and F0==F
                        z={('L',D):-1}
                        if u!=off:z[('Y',u)]=1
                        if v==j:z[('X',D)]=1
                        rels.append(z);counts['points']+=1
                counts['pivots']+=eliminate_sparse(rels,localvars,xvars,row);counts['rows']+=1;off+=n
            assert off<=P<=Q
    assert counts['rows']==h*sum(n for _,n,_ in data)
    assert counts['points']==counts['pivots']+counts['rows']
    print('grid',P,Q,'copies',h,'specs',groups,dict(counts),'primary',sorted(expected.items()),flush=True)
    return counts
if __name__=='__main__':
    specs=[
      [(2,3,1),(2,3,1)],[(2,3,1),(2,3,2)],[(2,3,2),(2,3,2)],
      [(2,3,1),(3,3,1)],[(2,3,2),(3,3,1)],[(2,3,2),(3,3,2)],
      [(2,3,1),(3,3,1),(2,2,1)],[(2,4,1),(2,3,1)],[(3,3,1),(3,3,1)],
      [(2,3,1),(5,3,1)],[(2,3,1),(2,3,1),(2,3,1)]]
    entries=snf=local=0
    for spec in specs:
        A,C=tensor(spec);primes=sorted({x[0] for x in spec});ex=expected_snf(C,primes)
        for p in primes:
            r=local_profile(C,p);power=max(r).bit_length()+1
            assert local_smith(A,p,power)==r;local+=1
        if A.rows<=150:
            S=smith_normal_form(A,domain=ZZ)
            assert Counter(abs(int(S[i,i])) for i in range(S.rows))==ex;snf+=1
        entries+=A.rows*A.cols
        assert prod(x**c for x,c in ex.items())==prod(x**c for x,c in C.items())
        print('tensor',spec,'n',A.rows,'Smith',sorted(ex.items()),flush=True)
    print('tensor entries',entries,'integer Smith',snf,'local Smith',local,flush=True)
    cases=[(7,41,[[(2,3,1),(2,3,1)],[(3,3,1)]],4),
           (11,97,[[(2,3,1),(3,3,1)]],3),
           (13,181,[[(2,3,2),(3,3,1)]],2),
           (13,191,[[(2,3,2),(2,3,2)]],2),
           (17,293,[[(2,3,2),(3,3,2)]],1),
           (17,307,[[(2,3,1),(5,3,1)],[(2,3,2),(2,3,1)]],1)]
    total=Counter()
    for p,q,s,h in cases:total.update(replay(p,q,s,h))
    print('grid total',dict(total),'PASS',flush=True)
    # Integer allocation checks for several rational real-scale weights.
    from fractions import Fraction as F
    alloc=0
    from sympy import nextprime
    for p in [101,1009,10007,100003,1000003,10000019]:
        P=p*p;Q=int(nextprime(P))**2
        U=min(P,Q//(P-1));H=max(2,U.bit_length());V=U//H
        for pows in [(F(1,2),F(1,2)),(F(1,3),F(2,3)),(F(1,5),F(2,5)),(F(1,3),F(1,3),F(1,3)),(F(1,8),F(3,8),F(1,2))]:
            assert sum(pows)<=1
            for ts in [(1,1,1),(2,2,2),(1,2,3),(2,4,6)]:
                dims=[]
                for l,t,a in zip([2,3,5],ts,pows):
                    d=3;k=l*l+l
                    if (t*k)**a.denominator>V**a.numerator:break
                    while (t*(l*k+l))**a.denominator<=V**a.numerator:k=l*k+l;d+=1
                    dims.append(t*k)
                if len(dims)!=len(pows):continue
                n=prod(dims);g=P//n;N0=n*g*(P-1)
                assert n<=V<=U//H and n*(P-1)<=Q and (P-1)*P*(H-1)<=H*N0
                assert all(N0%t==0 for t in ts[:len(pows)])
                alloc+=1
    assert alloc>0
    print('exact multiple-scale allocation controls',alloc,'PASS',flush=True)
