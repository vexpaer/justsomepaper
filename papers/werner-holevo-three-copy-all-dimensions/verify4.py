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
    out=[]
    for trans in (0,1):
        seq=tuple(inv(P[i]) if trans else P[i] for i in a)
        for l,r in product(P,repeat=2):
            out.append(tuple(sorted(idx[mul(l,mul(p,r))] for p in seq)))
    return min(out)
acts=list(product(range(6),repeat=4))
keys=[key(a) for a in acts]; reps=sorted(set(keys))
orbits=[[a for a,k in zip(acts,keys) if k==rep] for rep in reps]
assert len(orbits)==10
WT=np.array([[int(k==rep) for rep in reps] for k in keys],dtype=np.int64)
E=np.array([[2,0],[-1,1],[-1,-1]],dtype=np.int64)
pm=[np.eye(3,dtype=np.int64)[:,p] for p in P]
original=[np.ones((6,1,1),dtype=np.int64),
          np.array([(-1)**(3-cyc(p)) for p in P],dtype=np.int64).reshape(6,1,1),
          np.array([E.T@v@E for v in pm])]

def nullspace(a):
    b=[list(map(Q,row)) for row in a]
    m,n=len(b),len(b[0])
    pos=0; piv=[]
    for i in range(n):
        j=next((j for j in range(pos,m) if b[j][i]),None)
        if j is None: continue
        b[pos],b[j]=b[j],b[pos]
        scale=b[pos][i];b[pos]=[v/scale for v in b[pos]]
        for j in range(m):
            if j==pos: continue
            scale=b[j][i];b[j]=[u-scale*v for u,v in zip(b[j],b[pos])]
        piv.append(i);pos+=1
    V=[]
    for i in range(n):
        if i in piv: continue
        v=[Q(0)]*n; v[i]=Q(1)
        for j,k in enumerate(piv):v[k]=-b[j][i]
        V.append(v)
    return V

def test_rows(lab,sel,g):
    V0=list(product(*[range(1+(i==2)) for i in sel]))
    exps=[sum(v)//2 for v in V0]
    pair=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    a=[]
    for pp in pair:
        if any(sel[i]!=sel[j] for i,j in pp): continue
        a.append([int(all(v[i]==v[j] for i,j in pp)) *
                  (3**sum(sel[i]==2 and v[i]==0 for i,j in pp) if lab=="reg" else 1)
                  for v in V0])
    K=nullspace(a or [[0]*len(V0)])
    if lab=="reg":return K
    return [[z*g**(max(e for u,e in zip(v,exps) if u)-k) if z else Q(0)
             for z,k in zip(v,exps)] for v in K]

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
    sc=s*(s+r); diag=np.diag([r*s,r*(s+r)])
    a=np.array([1,1]); b=np.array([1,-1])
    m=[sc*np.array([1,1,0,0,0,0]).reshape(6,1,1),
       sc*np.array([1,-1,0,0,0,0]).reshape(6,1,1),
       np.array([diag,np.diag([1,-1])@diag,sc*np.outer(a,a),sc*np.outer(a,b),sc*np.outer(b,a),sc*np.outer(b,b)])]
    return {'reg':[sc*x for x in original],'A':m}

def target_int(r,s,degree):
    # Common clearing denominator 81*65536*s^(degree+12).
    t=[(2*s+r)**cyc(p)*r**(3-cyc(p)) for p in P]
    v=[t[i]-t[idx[mul(TA,p)]] for i,p in enumerate(P)]
    out=[]
    for orb in orbits:
        tr=16*s*s*sum(t[a]*t[b]*t[c]*t[d] for a,b,c,d in orb)
        assert tr%(2*s+r)**2==0
        value=tr//(2*s+r)**2-sum(v[a]*v[b]*v[c]*v[d] for a,b,c,d in orb)
        out.append(81*value*(s+r)**4*s**(degree-4))
    return out

with Path(__file__).with_name('certificate4.json').open() as f:
    cert=json.load(f)
degree=cert['degree']; assert degree==8
G=[]
for lab,sel,hs in cert['gram']:
    sel=tuple(sel); n=len(test_rows(lab,sel,Q(2)))
    assert len(hs)==degree+1
    H=[reconstruct(h,n) for h in hs]
    for h in H: positive_definite(h)
    G.append((lab,sel,H))
assert len(G)==24
s=degree+12
for r in range(s+1):
    L=scaled_blocks(r,s); y=Q(r,s); g=1+y
    weights=[comb(degree,j)*r**j*(s-r)**(degree-j) for j in range(degree+1)]
    v=[Q(0)]*len(orbits)
    for lab,I,hs in G:
        Bs=[L[lab][i] for i in I]
        prodmat=np.einsum('aij,bkl,cuv,dwp->abcdikuwjlvp',*Bs)
        n=int(np.prod([len(T[0]) for T in Bs]))
        # Absolute sum bound is 1296*(6*s*(s+r))^4 < 2^63 for s<=20.
        assert 1296*(6*s*(s+r))**4<2**63
        M=np.einsum('aij,an->nij',prodmat.reshape(1296,n,n),WT)
        K0=test_rows(lab,I,g)
        Kscale=[[9*s*s*w for w in row] for row in K0]
        assert all(w.denominator==1 for row in Kscale for w in row)
        K=np.array(list(map(lambda row:list(map(int,row)),Kscale)),dtype=object)
        q=len(hs[0])
        H=[[sum(w*h[a][b] for w,h in zip(weights,hs)) for b in range(q)] for a in range(q)]
        for j0,mm in enumerate(M):
            B0=K@mm.astype(object)@K.T
            v[j0]+=65536*sum(B0[a,b]*H[b][a] for a in range(q) for b in range(q))
    assert v==target_int(r,s,degree),r
print(f"Verified {len(G)*(degree+1)} positive rational Gram matrices and {(s+1)*len(orbits)} exact four-copy interpolation identities.")
