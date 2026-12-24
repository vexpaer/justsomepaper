from fractions import Fraction
from functools import lru_cache
from math import prod, lcm
import sympy as sp
from sympy.polys.domains import QQ
x=sp.Symbol("x")

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def primes(n):
    return list(sp.factorint(n))
def index(n):
    return int(n**3*prod(Fraction(p*p-1,p*p) for p in primes(n)))
def J2(n):
    return int(n*n*prod(Fraction(p*p-1,p*p) for p in primes(n)))
def poles(n,M):
    return sum(J2(d) for d in set().union(*(divisors(n*m) for m in range(1,M+1))))

def rank_cols(cols,K):
    if not cols:return 0
    # Gaussian elimination over Q(zeta), using row vectors (coefficient positions).
    a=[list(c[:K+1]) for c in cols];rank=0
    for j in range(K+1):
        piv=next((i for i in range(rank,len(a)) if a[i][j]),None)
        if piv is None:continue
        a[rank],a[piv]=a[piv],a[rank]
        v=a[rank][j]
        a[rank]=[z/v for z in a[rank]]
        for i in range(rank+1,len(a)):
            t=a[i][j]
            if t:a[i]=[y-t*z for y,z in zip(a[i],a[rank])]
        rank+=1
        if rank==len(a):break
    return rank

def matrices(n,K):
    F=QQ.algebraic_field(sp.CRootOf(sp.cyclotomic_poly(n,x),0))
    z=F.convert(F.ext);one=F.one;zero=F.zero
    e=[zero]*(K+1); e[0]=-one/12
    for k in range(1,K//n+1):
        e[n*k]=F.convert(2*sum(divisors(k)))
    # weight-one completed zeta and weight-two negative scaled wp
    U=[]; W=[]
    zpow=[z**j for j in range(n)]
    for a in range(n):
      for b in range(n):
        if not a and not b:continue
        c=[zero]*(K+1);d=c[:];t=zpow[b]
        if a:
          c[0]=one*a/n-one/2
          for ell in range(1,K//min(a,n-a)+1):
            pos=zpow[(b*ell)%n]; neg=zpow[(-b*ell)%n]
            for v in range(a*ell,K+1,n*ell):
                c[v]-=pos;d[v]-=ell*pos
            for v in range((n-a)*ell,K+1,n*ell):
                c[v]+=neg;d[v]-=ell*neg
        else:
          c[0]=(t+one)/(2*(t-one));d[0]=-t/(t-one)**2
          for ell in range(1,K//n+1):
            pos=zpow[(b*ell)%n];neg=zpow[(-b*ell)%n]
            for v in range(n*ell,K+1,n*ell):
              c[v]-=pos-neg;d[v]-=ell*(pos+neg)
        U.append(c);W.append([dd+ee for dd,ee in zip(d,e)])
    const=[one]+[zero]*K
    return U,W,e,const

def cutoff(n):
    I=index(n);K=max(8,I//6+6)
    while True:
        U,W,E,C=matrices(n,K)
        r0=rank_cols(U,I//12);r1=rank_cols(W,I//6)
        # Rank targets proven in the manuscript.
        K0=next((j for j in range(K+1) if rank_cols(U+[E,C],j)==r0+2),None)
        K1=next((j for j in range(K+1) if rank_cols(W+[E],j)==r1+1),None)
        if K0 is not None and K1 is not None:return I,r0,r1,K0,K1
        K*=2

if __name__=="__main__":
    for n in [3,4,5,6,7,8]:
      I,r0,r1,K0,K1=cutoff(n)
      print('n,index,rank_U,rank_W,K0,K1:',n,I,r0,r1,K0,K1,flush=True)
      for M in (1,2,3,5):
        P=poles(n,M)
        L=lcm(*(n*m for m in range(1,M+1)))
        direct=set()
        for m in range(1,M+1):
            d=n*m;step=L//d
            direct.update((a*step,b*step) for a in range(d) for b in range(d))
        assert len(direct)==P
        B=max(K0,K1,(2*P+2)*I//12);s=B//n+1
        assert n*s>B and n*(s-1)<=B
        assert P<=n*n*sum(m*m for m in range(1,M+1))
        print(' M, pole union, B, sufficient s:',M,P,B,s,flush=True)
