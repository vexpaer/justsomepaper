"""Exact rank-five preparation via rational Bernstein coefficient certificates."""
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement,permutations
from math import prod
from pathlib import Path
import json
d=json.loads((Path(__file__).parent/'cert.json').read_text())
N=16;k=5
def solve(A,b):
    M=[list(map(Q,row))+[Q(v)] for row,v in zip(A,b)];n=len(M)
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]);M[i],M[j]=M[j],M[i]
        p=M[i][i];M[i]=[v/p for v in M[i]]
        for j in range(n):
            if j!=i:
                s=M[j][i]
                if s:M[j]=[v-s*w for v,w in zip(M[j],M[i])]
    return [r[-1] for r in M]
def moments(X):
    assert len(X)==N and all(len(row)==k for row in X)
    G=[[sum(row[i]*row[j] for row in X) for j in range(k)] for i in range(k)]
    solve(G,[1]*k) # full column rank
    P=[[sum(a*b for a,b in zip(x,y)) for y in X] for x in X]
    norm=sum(v*v for row in P for v in row);assert norm>0
    mass=[0]*N
    for a,b in product(range(N),repeat=2):
        v=sum((-1)**((i&b).bit_count())*P[i][i^a] for i in range(N))
        mass[a|b]+=v*v
    assert sum(mass)==N*norm
    W=tuple(Q(sum((-1)**((s&t).bit_count())*m for t,m in enumerate(mass)),N*norm) for s in range(N))
    # independent exact partial-trace calculation
    traces=[]
    for s in range(N):
        a=[i for i in range(N) if i&s==0];b=[i for i in range(N) if i&~s==0]
        traces.append(Q(sum(sum(P[i|t][j|t] for t in b)**2 for i in a for j in a),norm))
    V=tuple(sum((-1)**((s^t).bit_count())*traces[t] for t in range(N) if s&t==t) for s in range(N))
    assert W==V
    return W
W=[moments(X) for X in d['factors']]
def perm(w,p):
    assert sorted(p)==list(range(4))
    return tuple(w[sum(1<<p[i] for i in range(4) if S>>i&1)] for S in range(N))
def coeff(lo,hi,cap,labels):
    H=[1+lo,1+(lo+hi)/2,1+hi]
    Z=[lo,(lo+hi)/2,hi]
    K=[lo*(1+lo),(lo*(1+hi)+hi*(1+lo))/2,hi*(1+hi)]
    den=prod(H[a] for a in labels)
    assert den>0
    b=[]
    for s in range(N):
        num=prod(K[a] if s>>i&1 else H[a] for i,a in enumerate(labels))
        if s&8:num=cap*prod(Z[a] if s>>i&1 else Q(1) for i,a in enumerate(labels))-num
        b.append(num/den)
    return b
# degree elevation and bilinear-product identities for all test rational interpolation points
for l,h in [(Q(1,7),Q(8,9)),(Q(0),Q(1))]:
    for u in [Q(i,17) for i in range(18)]:
        B=[(1-u)**2,2*u*(1-u),u*u]; x=l+(h-l)*u
        H=[1+l,1+(l+h)/2,1+h];Z=[l,(l+h)/2,h];K=[l*(1+l),(l*(1+h)+h*(1+l))/2,h*(1+h)]
        assert sum(a*b for a,b in zip(B,H))==1+x
        assert sum(a*b for a,b in zip(B,Z))==x
        assert sum(a*b for a,b in zip(B,K))==x*(1+x)
print('Full-column-rank factors and exact Pauli/partial-trace agreement:',len(W))
for region in d['regions']:
    f=Q(region['f']);rho=Q(region['radius']);lo=2*(f-rho)-1;hi=2*(f+rho)-1;cap=(2*f)**4
    assert 4<cap<5 and 0<lo<hi<1
    assert Q(1,4)<=cap/(2*(1+hi)**3)<=cap/(2*(1+lo)**3)<=1
    actual=set();minw=Q(1)
    for cert in region['certificates']:
        labels=tuple(cert['labels']);assert labels in list(combinations_with_replacement(range(3),3)) and labels not in actual
        actual.add(labels);cols=[perm(W[i],p) for i,p in cert['columns']];assert len(cols)==N
        A=list(zip(*cols));b=coeff(lo,hi,cap,labels)
        a=solve(A,b);assert min(a)>0 and sum(a)==1
        assert all(sum(v*w for v,w in zip(row,a))==z for row,z in zip(A,b))
        minw=min(minw,min(a))
        # verify all permutations of the three nondistinguished sites directly
        for p in permutations(range(3)):
            pp=list(p)+[3]; bl=tuple(labels[p[i]] for i in range(3))
            assert perm(b,pp)==tuple(coeff(lo,hi,cap,bl))
    assert actual==set(combinations_with_replacement(range(3),3))
    print('f',f,'radius',rho,'product cap',float(cap),'10 reps cover 27, min exact positive weight',float(minw),flush=True)
print('All exact certificates verified.')
