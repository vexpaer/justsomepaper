#!/usr/bin/env python3
"""Exact checks for projective augmentation blocks and their grounded-cycle replay."""
from itertools import product
from collections import Counter
from math import prod
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form


def projective(ell,d):
    return [ (0,)*i+(1,)+tail for i in range(d) for tail in product(range(ell),repeat=d-i-1) ]

def coefficients(ell,d):
    a=[1]
    for _ in range(d):
        b=[0]*(len(a)+ell-1)
        for i,x in enumerate(a):
            for j in range(ell): b[i+j]+=x
        a=b
    return a

def expected(ell,d):
    a=coefficients(ell,d)
    return Counter({ell**(d-1-s):a[s*(ell-1)] for s in range(1,d)})

def local_smith(A,p,K):
    mod=p**K; A=[[x%mod for x in r] for r in A]; out=Counter(); e=0
    while A:
        n=len(A); assert all(len(r)==n for r in A)
        pos=next(((i,j) for i in range(n) for j in range(n) if A[i][j]%p),None)
        if pos is None:
            assert mod>p and all(x%p==0 for r in A for x in r)
            A=[[x//p for x in r] for r in A];mod//=p;e+=1;continue
        i,j=pos;A[0],A[i]=A[i],A[0]
        for r in A:r[0],r[j]=r[j],r[0]
        inv=pow(A[0][0],-1,mod); base=A[0]
        A=[[(r[k]-r[0]*inv*base[k])%mod for k in range(1,n)] for r in A[1:]]
        out[p**e]+=1
    return out

def make(ell,d,smith=True):
    U=projective(ell,d); v=len(U); w=(ell**(d-1)-1)//(ell-1); lam=(ell**(d-2)-1)//(ell-1)
    assert v==(ell**d-1)//(ell-1)
    A=[[int(sum(a*b for a,b in zip(x,y))%ell==0) for y in U] for x in U]
    assert all(sum(r)==w for r in A)
    for i in range(v):
        for j in range(i+1): assert sum(a*b for a,b in zip(A[i],A[j]))==(w if i==j else lam)
    B=[[A[i][j]-A[i][-1] for j in range(v-1)] for i in range(v-1)]
    assert all(sum(A[i][j]-A[i][-1] for i in range(v))==0 for j in range(v-1))
    ex=expected(ell,d)
    assert sum(ex.values())==v-1
    assert prod(k**v for k,v in ex.items())==ell**((d-2)*(v-1)//2)
    assert local_smith(B,ell,d-1)==ex
    if smith and ell<11:
        S=smith_normal_form(Matrix(B),domain=ZZ)
        assert Counter(abs(int(S[i,i])) for i in range(v-1))==ex
    return B,v*(v+1)//2,ex

def pack(P,Q,ell):
    L=min(P,Q//(P-1)); sizes=[]; k=ell;d=2
    while k<=L:
        sizes.append((k,d));k=ell*k+ell;d+=1
    rem=P; g=[]
    for k,d in reversed(sizes):
        while rem>=k:g.append((k,d));rem-=k
    return g,rem

def loc(id,p):
    P=p*p; D,u=divmod(id,P); return (D%p+p*(u%p),D//p+p*(u//p))

def crt(x,y,P,Q): return (x+P*((y-x)*pow(P,-1,Q)%Q))%(P*Q)

def replay(p,q,ell,limit=None):
    P=p*p;Q=q*q; groups,rem=pack(P,Q,ell)
    mats={d:make(ell,d,False)[0] for k,d in groups}; K=max([k for k,d in groups]+[0]); h=min(P-1,limit or P-1)
    assert K*h<=Q
    retained=0; rows=0; coords=0; pivots=0; group_start=0; order_exp=0
    starts=[]
    for k,d in groups:starts.append((group_start,k,d));group_start+=k;order_exp+=h*(d-2)*k//2
    # Use all chosen groups, same right block per row and active-leaf copy; distinct leaves inside it.
    for j in range(h):
        for s in range(K):
            F=j*K+s; yoffset=0; seen=set()
            for start,k,d in starts:
                if s>=k:continue
                row=mats[d][s]; local=[]; chosenY=set(range(yoffset+1,yoffset+k)); chosenL=set(range(start,start+k)); localvars=[('L',t) for t in sorted(chosenL)]+[('Y',t) for t in sorted(chosenY)]; xvars=[('X',start+t) for t in range(k)]
                for t,a in enumerate(row):
                    yl=[yoffset+t,yoffset+(t+1)%k]; xl=[j if a==1 else P-1,j if a==-1 else P-1]
                    for v0,u in zip(xl,yl):
                        x=(start+t)*P+v0;y=F*Q+u;assert (x,y) not in seen;seen.add((x,y));retained+=1
                        xx=loc(x,p);yy=loc(y,q);xy=tuple(crt(i,k0,P,Q) for i,k0 in zip(xx,yy));assert tuple(z%P for z in xy)==xx and tuple(z%Q for z in xy)==yy
                        D0=(xy[0]%p)+p*(xy[1]%p); F0=(xy[0]%q)+q*(xy[1]%q);assert D0==start+t and F0==F
                        # Independent membership in chosen box, Y strip, X strip.
                        terms={('L',D0):-1}
                        if u in chosenY:terms[('Y',u)]=1
                        if v0==j:terms[('X',D0)]=1
                        local.append(terms);coords+=1
                # Direct sparse, integral unit pivot elimination of the local variables.
                for z in localvars:
                    i=next(i for i,a in enumerate(local) if abs(a.get(z,0))==1);x=local.pop(i);c=x[z]
                    for a in local:
                        f=a.get(z,0)*c
                        if f:
                            for key,val in x.items():
                                a[key]=a.get(key,0)-f*val
                                if not a[key]:a.pop(key)
                    pivots+=1
                assert len(local)==1; got=[local[0].get(v,0) for v in xvars];assert got==row or got==[-a for a in row]
                rows+=1;yoffset+=k
            assert yoffset<=P<=Q
    assert rows==h*sum(k for k,d in groups)
    assert retained==pivots+rows
    return {'P':P,'Q':Q,'ell':ell,'copies':h,'groups':groups,'discard':rem,'rows':rows,'points':retained,'pivots':pivots,'CRT':coords,'order_exponent':order_exp}

if __name__=='__main__':
    tests=[(2,2),(2,3),(2,4),(2,5),(2,6),(3,2),(3,3),(3,4),(3,5),(5,2),(5,3),(5,4),(7,3),(11,3)]
    g=0
    for ell,d in tests:
        B,c,e=make(ell,d);g+=c;print('design',ell,d,len(B),sorted(e.items()),flush=True)
    print('exact Gram entries',g,'direct Smith matrices',sum(ell<11 for ell,d in tests),'local Smith matrices',len(tests),flush=True)
    profile=0
    from fractions import Fraction
    for ell in [2,3,5,7,11]:
        for d in [10,20,40,80]:
            es=expected(ell,d); k=(ell**d-ell)//(ell-1)
            assert sum(es.values())==k
            # The symmetric coefficient formula has exponent e=d-1-s; exact weighted mean.
            coeff=coefficients(ell,d); counts=[coeff[s*(ell-1)] for s in range(1,d)]
            assert sum(counts)==k and counts==counts[::-1]
            assert sum((d-1-s)*counts[s-1] for s in range(1,d))*2==(d-2)*k
            bad=sum(counts[s-1] for s in range(1,d) if 4*abs(2*s-d)>d)
            # Unconditional variance of the digit sum is d(ell^2-1)/12; threshold d(ell-1)/8.
            assert Fraction(bad,ell**d)<=Fraction(64*(ell*ell-1),12*d*(ell-1)**2)
            profile+=1
    print('bulk profile exact coefficient identities and Chebyshev controls',profile,flush=True)
    cases=[(2,3,2,None),(3,7,2,None),(5,13,2,None),(5,17,3,None),(7,41,5,7),(7,43,3,7),(11,61,7,5),(11,83,11,3),(5,11,5,5),(7,29,2,9),(7,47,3,4),(11,83,7,2),(13,151,11,1)]
    total=Counter()
    for p,q,ell,limit in cases:
        z=replay(p,q,ell,limit);total.update({k:z[k] for k in ['rows','points','pivots','CRT']});print('grid',z,flush=True)
    print('grid total',dict(total),'PASS',flush=True)
