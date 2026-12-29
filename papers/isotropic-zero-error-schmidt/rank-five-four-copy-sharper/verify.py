from fractions import Fraction as Q
from itertools import product,permutations
from math import comb
import json,pathlib
p=pathlib.Path(__file__).parent
d=json.loads((p/'factors.json').read_text())
n=4;N=16;k=5;F=Q(d['fidelity']);r=2*F-1
def parity(x):return x.bit_count()%2
def moments(X):
    P=[[sum(X[i][a]*X[j][a] for a in range(k)) for j in range(N)] for i in range(N)]
    norm=sum(v*v for row in P for v in row)
    assert norm>0
    # B[S] = squared Frobenius norm of partial trace over S / norm
    B=[]
    for S in range(N):
        q=[j for j in range(N) if j&S==0]
        s=[j for j in range(N) if j&~S==0]
        B.append(Q(sum(sum(P[i|u][j|u] for u in s)**2 for i in q for j in q),norm))
    W=[sum((-1)**parity(S^U)*B[U] for U in range(N) if U&S==U) for S in range(N)]
    # Independent Walsh in Pauli basis: P expanded via real X,Y,Z actions.
    A=[0]*N
    for a in range(N):
        for b in range(N):
            # Pauli indexed by flip a and sign b; phase drops on abs square.
            v=sum((-1)**parity(i&b)*P[i][i^a] for i in range(N))
            A[a|b]+=v*v
    W2=[sum(Q(A[T],norm)*Q((-1)**parity(S^U),2**(n-U.bit_count())) for U in range(N) if U&S==U for T in range(N) if T&U==0) for S in range(N)]
    assert W==W2,(W,W2)
    return W
def solve(A,b):
    A=[list(map(Q,row))+[Q(v)] for row,v in zip(A,b)]
    m=len(A)
    for i in range(m):
        j=next(j for j in range(i,m) if A[j][i])
        A[i],A[j]=A[j],A[i];v=A[i][i];A[i]=[x/v for x in A[i]]
        for j in range(m):
            if j!=i:
                v=A[j][i];A[j]=[a-v*b for a,b in zip(A[j],A[i])]
    return [a[-1] for a in A]
for X in d['factors']:
    gram=[[sum(row[i]*row[j] for row in X) for j in range(k)] for i in range(k)]
    solve(gram,[1]*k)
W=[moments(X) for X in d['factors']]
T=[[sum(Wi[S] for S in range(N) if S.bit_count()==j)/comb(n,j) for Wi in W] for j in range(n+1)]
weights=solve(T,[r**j for j in range(n+1)])
assert min(weights)>0 and sum(weights)==1
assert all(sum(T[j][i]*weights[i] for i in range(5))==r**j for j in range(5))
print('F=',F,'weights',*[float(v) for v in weights])
# Full permutation hull, exact rank and positive weights.
def pm(S,p):return sum(1<<p[i] for i in range(n) if S>>i&1)
columns=[];split=[]
for v,w in zip(W,weights):
    orbit=sorted(set(tuple(v[pm(S,p)] for S in range(N)) for p in permutations(range(n))))
    columns+=orbit;split += [w/len(orbit)]*len(orbit)
b=[r**S.bit_count() for S in range(N)]
assert all(sum(v[S]*w for v,w in zip(columns,split))==b[S] for S in range(N))
# exact independent column basis
basis=[];pivots=[]
for i,col in enumerate(columns):
    v=list(col)
    for j,u in basis:
        c=v[j];v=[a-c*b for a,b in zip(v,u)]
    if any(v):
        j=next(j for j,x in enumerate(v) if x)
        pivot=v[j];v=[x/pivot for x in v]
        basis.append((j,v));pivots.append(i)
        if len(basis)==N:break
assert len(pivots)==N
pivots=[0,10,7,5,74,64,81,83,66,65,11,8,3,54,34,88]
C=[[columns[i][j] for i in pivots] for j in range(N)]
inv=list(zip(*(solve(C,[int(i==j) for i in range(N)]) for j in range(N))))
K=max(sum(abs(x) for x in row) for row in inv)
# F coordinate perturbations ≤rho: since 2F_i−1∈[0,1], products change ≤2n rho.
rho=Q(1,10**11)
assert K < 1140816 and min(split)>Q(2515,10**7)
assert K*2*n*rho<min(split)
print('permutation columns',len(columns),'pivots',len(pivots),'min split',float(min(split)),'inverse infinity norm',float(K),'rho',rho)
assert (2*(F-rho))**4>4
assert (2*(F+Q(311391,10**9)))**4>5
print('Exact verification passed.')
