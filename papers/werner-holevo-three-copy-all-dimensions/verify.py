"""Exact verification of the dimension-uniform symmetric-extension certificate.
No numerical optimization is run. Only Python integers and rational numbers
are used for the affine identities and the Gram positivity checks.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from pathlib import Path
import json
import numpy as np

P=list(permutations(range(3)))
I=P[0]; SW=(0,2,1); TA=(1,0,2)
idx={p:i for i,p in enumerate(P)}
def mul(p,q): return tuple(p[q[i]] for i in range(3))
def inv(p): return tuple(p.index(i) for i in range(3))
def cyc(p):
    seen=set(); result=0
    for j in range(3):
        if j in seen: continue
        result+=1
        while j not in seen:
            seen.add(j); j=p[j]
    return result
def key(a):
    o=[]
    for trans in (0,1):
        bet=tuple(inv(P[i]) if trans else P[i] for i in a)
        for l,r in product((I,SW),repeat=2):
            o.append(tuple(sorted(idx[mul(l,mul(p,r))] for p in bet)))
    return min(o)
acts=list(product(range(6),repeat=3))
keys=[key(a) for a in acts]; reps=sorted(set(keys))
orbits=[[a for a,k in zip(acts,keys) if k==rep] for rep in reps]
assert len(orbits)==14
WT=np.array([[int(k==rep) for rep in reps] for k in keys],dtype=np.int64)
swapAidx=np.array([idx[mul(TA,mul(p,TA))] for p in P])
E=np.array([[2,0],[-1,1],[-1,-1]],dtype=np.int64)
pm=[np.eye(3,dtype=np.int64)[:,p] for p in P]
original=[np.ones((6,1,1),dtype=np.int64),
          np.array([(-1)**(3-cyc(p)) for p in P],dtype=np.int64).reshape(6,1,1),
          np.array([E.T@v@E for v in pm])]

def kernel(lab,sel,g):
    eye=lambda n: list(np.eye(n,dtype=np.int64))
    if lab=='reg':
        return {(0,1,2):[(0,1)],(0,2,2):[(1,0,0,-3)],
                (1,2,2):[(0,1,0,0),(0,0,1,0)],
                (2,2,2):[(1,0,0,-3,0,-3,-3,0)]}[sel]
    if lab=='A':
        if sel in ((0,0,2),(1,1,2),(0,1,2)): return eye(2)
        if sel==(1,2,2): return eye(4)
        if sel==(2,2,2): return eye(8)
    if sel in ((0,0,2),(1,1,2)): return [(g,1)]
    if sel==(0,1,2): return eye(2)
    if sel in ((0,2,2),(1,2,2)): return [(0,1,0,0),(0,0,1,0),(-g,0,0,1)]
    assert lab=='B' and sel==(2,2,2)
    return [(g,0,0,-1,0,-1,-1,0),(0,1,0,0,0,0,1,0),
            (0,0,1,0,0,1,0,0),(0,0,0,1,1,0,0,0),(0,0,0,g,0,g,g,1)]

def positive_definite(a):
    a=[list(row) for row in a]
    for i in range(len(a)):
        z=a[i][i]
        assert z>0,"nonpositive exact LDL pivot"
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                a[j][k]-=a[i][j]*a[i][k]/z

def reconstruct(row,n):
    assert len(row)==n*(n+1)//2
    A=[[Q(0) for _ in range(n)] for __ in range(n)]
    c=iter(row)
    for i in range(n):
        for j in range(i,n):
            A[i][j]=A[j][i]=Q(next(c))
    return A

def scaled_blocks(r,s):
    # All local matrices are multiplied by s(s+r); W basis by s later.
    sc=s*(s+r); diag=np.diag([r*s,r*(s+r)])
    a=np.array([1,1]); b=np.array([1,-1])
    m=[sc*np.array([1,1,0,0,0,0]).reshape(6,1,1),
       sc*np.array([1,-1,0,0,0,0]).reshape(6,1,1),
       np.array([diag,np.diag([1,-1])@diag,sc*np.outer(a,a),
                 sc*np.outer(a,b),sc*np.outer(b,a),sc*np.outer(b,b)])]
    return {'reg':[sc*x for x in original],'A':m,'B':[x[swapAidx] for x in m]}

def target_int(r,s,degree):
    # Target row multiplied by 4096*s^(degree+8).
    t=[(2*s+r)**cyc(p)*r**(3-cyc(p)) for p in P]
    v=[t[i]-t[idx[mul(TA,p)]] for i,p in enumerate(P)]
    rt=[]
    for orb in orbits:
        a=4*s*sum(t[i]*t[j]*t[k] for i,j,k in orb)
        assert a%(2*s+r)==0
        c=a//(2*s+r)-sum(v[i]*v[j]*v[k] for i,j,k in orb)
        rt.append(c*(s+r)**3*s**(degree-4))
    return rt

with Path(__file__).with_name('certificate.json').open() as f:
    cert=json.load(f)
degree=cert['degree']; assert degree==6
G=[]
for lab,sel,hs in cert['gram']:
    sel=tuple(sel)
    n=len(kernel(lab,sel,Q(2)))
    assert len(hs)==degree+1
    H=[reconstruct(h,n) for h in hs]
    for h in H: positive_definite(h)
    G.append((lab,sel,H))
assert len(G)==16
s=degree+8
for r in range(s+1):
    L=scaled_blocks(r,s)
    y=Q(r,s); g=1+y
    weights=[comb(degree,j)*r**j*(s-r)**(degree-j) for j in range(degree+1)]
    v=[Q(0)]*len(orbits)
    for lab,(i,j,k),hs in G:
        M=L[lab]
        # Exact int64 convolutions. For s=14,r<=14 local entries are <=2352,
        # orbit size <=216, K entries <=42, and block size <=8; even the full
        # sum of absolute products is <2^63. Later scaling uses Python ints.
        prodmat=np.einsum('aij,bkl,cuv->abcikujlv',M[i],M[j],M[k])
        n=M[i].shape[1]*M[j].shape[1]*M[k].shape[1]
        blocks=np.einsum('aij,an->nij',prodmat.reshape(216,n,n),WT)
        K=np.array([[int(s*w) for w in row] for row in kernel(lab,(i,j,k),g)],dtype=np.int64)
        assert max(abs(int(z)) for z in K.ravel())<=3*s
        X=np.einsum('pi,nij,qj->npq',K,blocks,K)
        q=len(hs[0])
        H=[[sum(w*h[a][b] for w,h in zip(weights,hs)) for b in range(q)] for a in range(q)]
        for j0,mm in enumerate(X):
            v[j0]+=4096*sum(int(mm[a,b])*H[b][a] for a in range(q) for b in range(q))
    assert v==target_int(r,s,degree),r
print(f"Verified {len(G)*(degree+1)} positive rational Gram matrices and {(s+1)*len(orbits)} exact interpolation identities.")
print("Dimension-uniform upper bound: (d-1)/(4d) for three-copy antisymmetric product overlap.")
