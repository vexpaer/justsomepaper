from math import prod
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random
from cograph_stationary_cut import solve
from weighted_rankwidth1_check import random_instance

def exact_cut(A,t,p):
    n=len(A);ans=Q(0)
    for B in range(1<<n):
        I=[i for i in range(n) if B>>i&1];J=[i for i in range(n) if not B>>i&1]
        r,z=solve([[A[i][j]for j in J]for i in I],[t[i] for i in I],p)
        if z is not None:ans+=Q((-1)**len(I),p**r*2**n)
    return ans

def exact_pauli(A,t,p):
    n=len(A);E=[0]*p
    for x in product(range(p),repeat=n):
        w=sum(bool(xi or sum(a*j for a,j in zip(row,x))%p) for xi,row in zip(x,A))
        sign=(-1)**w
        j=sum(a*b for a,b in zip(x,t))%p
        E[j]+=sign*(p-1)**(n-w)
    assert len(set(E[1:]))==1
    return Q(E[0]-E[1],(2*p)**n)

if __name__=='__main__':
    rng=Random(4203122026)
    count=0
    for p,m in ((2,8),(3,7),(5,5),(7,4)):
        for n in range(2,m+1):
            for _ in range(8):
                A,t=random_instance(n,p,rng)
                tt=[rng.randrange(p) for _ in range(n)]
                v=exact_cut(A,tt,p)
                assert v==exact_pauli(A,tt,p) and 0<=v<=Q(p-1,2*p)**(n//2)/2**(n%2)
                count+=1
        print(p,count,flush=True)
