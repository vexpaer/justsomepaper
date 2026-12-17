"""Exact finite-field checks of mixed determinant-square strip factors.
The asymptotic estimates, complex norm comparison and rational descent
are justified in the proof, not inferred from reduction modulo a prime.
"""
from functools import lru_cache
from itertools import product
from math import gcd, prod, lcm

M, G = 2521, 17

@lru_cache(None)
def units(n):
    return tuple(i for i in range(1, n) if gcd(i,n)==1) if n>1 else (0,)

def prim(n):
    return next(a for a in units(n)
                if len({pow(a,k,n) for k in range(len(units(n)))})==len(units(n)))

G = prim(M)
def root(n, j, con=1):
    assert (M-1)%n==0
    return pow(G, (j*con % n)*((M-1)//n), M)

def inv(a):return pow(a%M,-1,M)

@lru_cache(None)
def logarithms(n):
    g=prim(n)
    return {pow(g,j,n):j for j in range(len(units(n)))}

def component(p,b,k,x,con):
    if not b:return 1
    n=p**b
    if p==2:
        if b==2:return 1 if x%4==1 else M-1
        a={(1,1):(0,0), (1,3):(1,0), (1,5):(0,1), (1,7):(1,1)}[(1,x%8)]
        return 1 if (k//2*a[0]+k%2*a[1])%2==0 else M-1
    logs=logarithms(n)
    return root(len(units(n)), k*logs[x%n], con)

def setup(P,codes,restricted,cs,con):
    f=prod(p**b for p,(b,k) in zip(P,codes))
    opts=[]
    for p,restr,c in zip(P,restricted,cs):
        h=3 if p==2 and restr else 1
        opts.append(((1,0,1),)+tuple((p**nu,u,root(p**nu,c*u,con) if restr else M-1)
            for nu in range(1,h+1) for u in (units(p**nu) if restr else (1,))))
    ell=lcm(f,*(p**(3 if p==2 and b else 1) for p,b in zip(P,restricted)))
    def chi(x,exclude=None,con=con):
        return prod(component(p,b,k,x,con) for p,(b,k) in zip(P,codes)
                    if p!=exclude)%M
    assert chi(-1)==M-1,(P,codes)
    return f,ell,opts,chi

def S(n,v):
    return (2*v-n)*inv(2*n)%M if v else 0

def test(P,codes,restricted,cs,con):
    f,ell,opts,chi=setup(P,codes,restricted,cs,con)
    Sf=sum(chi(r)*S(f,r) for r in units(f))%M
    direct=0; term_count=0
    @lru_cache(None)
    def stripped(D,k):
        return sum(chi(r)*S(D,k*r%D) for r in units(ell))*inv(len(units(ell)))%M
    for J in product(*opts):
        D=prod(d for d,u,w in J)
        if D==1: continue
        k=sum(u*(D//d) for d,u,w in J)
        assert gcd(k,D)==1
        term=stripped(D,k)
        if D%f:assert term==0,(P,codes,restricted,cs,con,D,f,k,term)
        else:
            outside=[p for p,(d,u,w),(b,e) in zip(P,J,codes) if d>1 and not b]
            pred=Sf*inv(chi(k)*len(units(D)))*prod(1-chi(p) for p in outside)%M
            assert term==pred
        direct=(direct+term*prod(w for d,u,w in J))%M
        term_count+=1
    factors=[]
    for p,(b,j),O in zip(P,codes,opts):
        s=0
        for d,u,w in O:
            if d==1:continue
            if b and d%p**b:continue
            # All other characters contributing to the phase can be evaluated at p.
            nu=0;a=d
            while a>1:nu+=1;a//=p
            local=component(p,b,j,u,-con)*pow(chi(p,exclude=p),-nu,M)
            s+=w*local*inv(len(units(d)))
        factors.append(s%M if b else (1+(1-chi(p))*s)%M)
    separated=Sf*prod(factors)%M
    assert direct==separated
    horizontal=sum(chi(r)*(root(ell,r,con)+1)*inv(root(ell,r,con)-1)
                   for r in units(ell))*inv(len(units(ell)))%M
    blocked=any(b>(3 if p==2 and sq else 1) for p,(b,j),sq in zip(P,codes,restricted))
    normden=prod(p**b for p,(b,j),sq in zip(P,codes,restricted) if b and not sq)
    return 2*direct%M,horizontal,normden,blocked,term_count

cases=[
 ((3,5),((1,1),(0,0)),(True,False)),
 ((3,5),((1,1),(0,0)),(False,True)),
 ((3,5),((0,0),(1,1)),(True,True)),
 ((2,3,5),((2,1),(0,0),(1,2)),(True,True,True)),
 ((2,3,5),((3,1),(1,1),(1,1)),(True,True,True)),
 ((2,3,5),((2,1),(0,0),(1,2)),(True,True,True)),
 ((2,3,5),((0,0),(1,1),(1,2)),(True,True,True)),
 ((2,3,5),((2,1),(0,0),(0,0)),(False,True,True)),
 ((2,3,5),((0,0),(2,1),(0,0)),(True,True,True)),
 ((2,3,5,7),((3,3),(0,0),(0,0),(1,1)),(True,True,False,True)),
 ((2,3,5,7),((0,0),(1,1),(1,2),(1,2)),(True,True,True,False)),
]
tests=norm=0
for P,codes,sq in cases:
    opts=[(1,3,5,7) if p==2 and restr else tuple(range(1,p)) if restr else (1,)
          for p,restr in zip(P,sq)]
    for cs in product(*opts):
        C,H,D,blocked,N=test(P,codes,sq,cs,1)
        Cb,Hb,Db,blockedb,Nb=test(P,codes,sq,cs,-1)
        tests+=N+Nb
        assert (D,blocked)==(Db,blockedb)
        if blocked: assert C==Cb==0
        else: assert (C*Cb*D-H*Hb)%M==0,(P,codes,sq,cs,C,H,Cb,Hb,D)
        norm+=1
print('Exact individual and separated Fourier/CRT terms:',tests)
print('Exact paired norm-ratio or vanishing tests:',norm)
