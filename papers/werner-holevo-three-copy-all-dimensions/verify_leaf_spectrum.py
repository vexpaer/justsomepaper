"""Independent exact verification of the two pendant recurrences."""
from random import Random
from fractions import Fraction as Q
from itertools import product
from verify_stabilizer_orbit_spectrum import exact_cut,exact_pauli

def pad(H,g,k,p):
    n=len(H)
    return [[0,k]+[0]*n,[k,0]+g]+[[0,g[i]]+row for i,row in enumerate(H)]

def check(A,t,p):
    H=[r[2:] for r in A[2:]];Hp=[r[1:] for r in A[1:]]
    g=A[1][2:];k=A[0][1];s=t[0];r=t[2:];L=Q(0)
    f=exact_cut(A,t,p);assert f==exact_pauli(A,t,p)
    if s:
        phase=-s*pow(k,-1,p)%p
        L=sum(exact_cut(H,[(x+c*y)%p for x,y in zip(r,g)],p) for c in range(p) if c not in [0,phase])/(4*p)
    else:
        L=-exact_cut(Hp,t[1:],p)/2+sum(exact_cut(H,[(x+c*y)%p for x,y in zip(r,g)],p) for c in range(1,p))/(2*p)
    assert L==f,(p,A,t,L,f)

def complement(A,v,r,p):
    return [[(a+r*A[i][v]*A[v][j])%p if i!=v and j!=v and i!=j else a for j,a in enumerate(row)] for i,row in enumerate(A)]

def check_orbit(p):
    from weighted_rankwidth1_check import random_instance, recover
    rng=Random(112922+p)
    for n in range(3,12):
        for _ in range(20):
            A,tree=random_instance(n,p,rng); recover(A,tree,p)
            def cherry(t):
                if type(t)==int:return None
                a,b=t
                if type(a)==int and type(b)==int:return a,b
                return cherry(a) or cherry(b)
            l,v=cherry(tree); ext=[j for j in range(n) if j not in [l,v]]
            if not any(A[l][i] for i in ext):pass
            elif not any(A[v][i] for i in ext):l,v=v,l
            else:
                j=next(j for j in ext if A[v][j])
                lam=(A[l][j]*pow(A[v][j],-1,p))%p;assert lam
                assert all(A[l][j]==lam*A[v][j]%p for j in ext)
                if not A[l][v]:A=complement(A,j,1,p)
                A=complement(A,v,-lam*pow(A[l][v],-1,p),p)
            assert A[l][v] and not any(A[l][i] for i in ext)
            recover(A,tree,p)
    return 180

if __name__=='__main__':
    rng=Random(4315027);a=b=0
    for p,lim in ((2,7),(3,6),(5,5),(7,4),(11,3)):
        for n in range(2,1+lim):
            for _ in range(10):
                H=[[0]*(n-2) for _ in range(n-2)]
                for i in range(n-2):
                    for j in range(i+1,n-2):H[i][j]=H[j][i]=rng.randrange(p)
                g=[rng.randrange(p) for _ in range(n-2)]
                A=pad(H,g,rng.randrange(1,p),p)
                qs=[rng.randrange(p) for _ in range(n)]
                for qs[0] in (0,rng.randrange(1,p)):
                    check(A,qs,p);a+=1
        b+=check_orbit(p)
        print(p,a,b,flush=True)
