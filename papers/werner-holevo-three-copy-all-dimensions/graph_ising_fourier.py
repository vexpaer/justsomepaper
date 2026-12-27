"""Independent cyclotomic exact recipe for equal-tester graph overlap (odd prime)."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from random import Random
from weighted_rankwidth1_check import oracle,random_instance

def char_overlap(A,p):
    n=len(A); edges=[(i,j,A[i][j]) for i in range(n) for j in range(i+1,n) if A[i][j]]
    aa=[0]*p;ss=[(z,(-1)**z.bit_count()) for z in range(1<<n)]
    rep=list(range(1,(p+1)//2))
    for a in product(rep,repeat=n):
        w=[(i,j,2*c*a[i]*a[j]) for i,j,c in edges];C=Counter()
        for s,d in ss:
            r=sum(c if ((s>>i)^(s>>j))&1==0 else -c for i,j,c in w)%p
            C[r]+=d
        for r,c in C.items():
            for s,d in C.items():aa[(r-s)%p]+=c*d
    assert len(set(aa[1:]))==1,(A,p,aa)
    return Q(aa[0]-aa[1],(2*p)**n)

def test():
    R=Random(38812026);ncase=0
    for p,maxn in ((3,10),(5,8),(7,6)):
        for n in range(2,maxn+1):
            for mode in (0,1,2):
                for _ in range(3):
                    if mode:
                        A=[[0]*n for _ in range(n)]
                        for i in range(n):
                            for j in range(i+1,n):
                                A[i][j]=A[j][i]=R.randrange(p) if R.random()<mode/2 else 0
                    else:A,_=random_instance(n,p,R)
                    h=char_overlap(A,p)
                    assert h==oracle(A,p)/2**n
                    if n%2:assert h==0
                    else:assert h<=Q(p-1,2*p)**(n//2)
                    ncase+=1
        print(p,ncase,flush=True)
if __name__=='__main__':test()
