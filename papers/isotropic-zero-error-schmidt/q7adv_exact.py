"""Exact rank-seven quantum seed proof at F=203/250."""
from itertools import product,combinations
from fractions import Fraction as Q
from math import comb
from q7_adv_812_data import DATA

def K(d,j):
    return sum((-1)**i*comb(j,i)*comb(4-j,d-i) for i in range(max(0,d-(4-j)),min(d,j)+1))
def moments(v,w):
    RE=[[sum(a*b+c*d for a,b,c,d in zip(v[i],v[j],w[i],w[j])) for j in range(16)] for i in range(16)]
    IM=[[sum(c*b-a*d for a,b,c,d in zip(v[i],v[j],w[i],w[j])) for j in range(16)] for i in range(16)]
    A=[0]*5
    for ops in product(range(4),repeat=4):
        re=im=0
        for i in range(16):
            sign=1; j=i
            for k,p in enumerate(ops):
                b=i>>k&1
                if p in (1,2):j^=1<<k
                if (p==2 and not b) or (p==3 and b):sign=-sign
            re+=sign*RE[i][j];im+=sign*IM[i][j]
        A[sum(op!=0 for op in ops)]+=re*re+im*im
    return [sum(Q(K(d,j)*A[j],sum(A)) for j in range(5)) for d in range(1,5)]
def solve(M,tar):
    n=len(tar);A=[list(row)+[rhs] for row,rhs in zip(M,tar)]
    for k in range(n):
        j=next(i for i in range(k,n) if A[i][k])
        A[k],A[j]=A[j],A[k]
        A[k]=[x/A[k][k] for x in A[k]]
        for i in range(n):
            if i!=k:
                z=A[i][k]
                A[i]=[x-z*y for x,y in zip(A[i],A[k])]
    return [row[-1] for row in A]
assert len(DATA)==4 and all(len(v)==len(w)==16 and all(len(x)==7 for x in v+w) for v,w in DATA)
s=(0,4,6,8,10,12,14)
distances=[(i^j).bit_count() for i,j in combinations(s,2)]
V=[[Q(2*distances.count(d),7) for d in range(1,5)]]+[moments(v,w) for v,w in DATA]
F=Q(203,250);r=2*F-1
t=[Q(1)]+[comb(4,j)*r**j for j in range(1,5)]
alpha=solve(list(zip(*[[Q(1)]+z for z in V])),t)
assert min(alpha)>Q(8,1000) and sum(alpha)==1
for j in range(4):
    assert sum(alpha[i]*V[i][j] for i in range(5))==t[j+1]
assert 16*F**4>6
print("Certified rank seven at F=203/250; all five rational weights are positive.")

