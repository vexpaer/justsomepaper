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

def replay(p,q,groups,copies):
    P=p*p;Q=q*q;h=min(copies,P-1);data=[];start=0;expected=Counter()
    for l,d,t in groups:
        M=chain(l,d,t);n=M.rows
        data.append((start,n,[[int(x) for x in row] for row in M.tolist()]))
        start+=n
        for a,c in profile(l,d,t).items():
            if a>1:expected[(l,a)]+=c*h
    assert start<=P
    K=max(n for _,n,_ in data);assert K*h<=Q
    counts=Counter()
    for j in range(h):
        for s in range(K):
            F=j*K+s;off=0;seen=set()
            for start,n,M in data:
                if s>=n:continue
                row=M[s];rel=[]
                localvars=[('L',start+i) for i in range(n)]+[('Y',off+i) for i in range(1,n)]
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
                        rel.append(z);counts['points']+=1
                for z in localvars:
                    i=next(i for i,r in enumerate(rel) if abs(r.get(z,0))==1);r=rel.pop(i);c=r[z]
                    for a in rel:
                        f=a.get(z,0)*c
                        if f:
                            for key,val in r.items():
                                a[key]=a.get(key,0)-f*val
                                if not a[key]:a.pop(key)
                    counts['pivots']+=1
                assert len(rel)==1
                got=[rel[0].get(('X',start+i),0) for i in range(n)]
                assert got==row or got==[-v for v in row]
                counts['rows']+=1;off+=n
            assert off<=P<=Q
    assert counts['rows']==h*sum(n for _,n,_ in data)
    assert counts['points']==counts['pivots']+counts['rows']
    print('grid',P,Q,h,groups,dict(counts),'primary factors',sorted(expected.items()),flush=True)
    return counts

if __name__=='__main__':
    pairs=[(2,3,t) for t in range(1,7)]+[(2,4,t) for t in range(1,5)]+[(3,3,t) for t in range(1,5)]+[(3,4,t) for t in (1,2,3)]+[(5,3,t) for t in (1,2,3)]+[(7,3,t) for t in (1,2)]
    entries=0;snf=0
    for l,d,t in pairs:
        A=chain(l,d,t);expect=profile(l,d,t);assert sum(expect.values())==A.rows
        assert prod(z**c for z,c in expect.items())==l**(t*(d-2)*(l**d-l)//(2*(l-1)))
        assert local_smith(A,l,t*(d-2)+2)==expect
        if A.rows<=90:
            S=smith_normal_form(A,domain=ZZ);assert Counter(abs(int(S[i,i])) for i in range(S.rows))==expect;snf+=1
        entries+=A.rows*A.cols
        print('chain',l,d,t,A.rows,sorted(expect.items()),flush=True)
    print('chain matrix entries',entries,'direct integral Smith',snf,'local Smith',len(pairs),flush=True)
    cases=[(5,17,[(2,3,2),(3,3,1)],4),
           (7,41,[(2,3,4),(3,3,2)],4),
           (7,43,[(2,4,2),(3,3,1)],4),
           (11,83,[(3,4,2),(2,3,6)],2),
           (11,97,[(2,4,3),(5,3,2)],3),
           (13,151,[(7,3,2),(3,3,4)],2),
           (7,31,[(2,3,2),(2,3,4),(2,3,1)],6)]
    total=Counter()
    for p,q,g,h in cases:total.update(replay(p,q,g,h))
    print('actual grid total',dict(total),'PASS',flush=True)
    # Exact allocation bounds, including growing chain sizes and varying primes.
    allocations=0
    for P,Q in [(49,1849),(121,6889),(961,1002001),(10009**2,100003**2),(100003**2,1000003**2),(100003**2,10000019**2)]:
        U=min(P,Q//(P-1))
        # Replace ceil(log U) by the larger integer bit_length for exact allocation tests.
        H=max(2,U.bit_length())
        for l in [2,3,5,7,11,19]:
            for t in [2,4,6,10,20,40,80,160]:
                d=3;k=l*l+l
                if t*H*k>U:continue
                while t*H*(l*k+l)<=U:k=l*k+l;d+=1
                assert t*H*k<=U<t*H*(l+1)*k
                assert t*k*(P-1)<=Q and t*k<=P
                g=P//(t*k);h=(P-1)*k*g
                assert 0<=P-t*k*g<t*k
                assert (P-1)*P*(H-1)<=t*h*H<=(P-1)*P*H
                assert k<l**d
                allocations+=1
    print('homocyclic exact allocation inequalities',allocations,'PASS',flush=True)
