"""Exact constructive rank-five qubit isotropic lower bounds for n=4,5,6."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb
import sympy as sp
import json
from pathlib import Path
DATA=json.loads(Path(__file__).with_name("certificates.json").read_text())

def kw(n,j,l):
    return sum((-1)**h*comb(l,h)*comb(n-l,j-h)
               for h in range(max(0,j-(n-l)),min(j,l)+1))
def diagonal(n,z,a):
    assert len(set(z))==len(a)==5 and max(z)<2**n and min(z)>=0 and min(a)>0
    D=sum(x*x for x in a)
    R=[Q(1)]+[Q(0)]*n
    for i,j in combinations(range(5),2):
        R[(z[i]^z[j]).bit_count()]+=2*a[i]*a[j]/D
    return R

def compact(n,s,a,c):
    assert 0<=s<=1 and min(a,c)>0
    D=a*a+2+2*c*c
    A0=(a+2+2*c)**2
    A1=(a+2*s)**2+2*a*a
    A3=(a-2*s)**2
    A2=8*D-A0-A1-A3
    A=[A0,A1,A2,A3]
    # Independent exact Pauli traces with real diagonal and off-diagonal
    # sqrt(1-s^2)/2; diagonal/off-diagonal contributions never coexist.
    d={0:a,1:(1+s)/2,2:(1+s)/2,3:c,4:c,5:(1-s)/2,6:(1-s)/2}
    off={(1,5):1,(5,1):1,(2,6):-1,(6,2):-1}
    B=[Q(0)]*4
    for word in product(range(4),repeat=3):
        z,v=Q(0),Q(0)
        for x in range(8):
            y=x; phase=0
            for i,ch in enumerate(word):
                bit=(x>>(2-i))&1
                if ch in (1,2): y^=1<<(2-i)
                if ch==2: phase+=1+2*bit
                if ch==3: phase+=2*bit
            phase%=4
            if phase%2:continue
            sg=1 if phase==0 else -1
            if x==y:z+=sg*d.get(x,0)
            else:v+=sg*Q(off.get((x,y),0),2)
        assert not(z and v)
        B[sum(ch!=0 for ch in word)]+=z*z+v*v*(1-s*s)
    assert A==B and sum(A)==8*D and min(A)>=0
    return [sum(kw(3,j,l)*A[l] for l in range(4))/(8*D) for j in range(4)]+[Q(0)]*(n-3)

def solve(n,f,seeds):
    cols=[]
    for seed in seeds:
        if seed[0]=='d':cols.append(diagonal(n,seed[1],list(map(Q,seed[2]))))
        else:cols.append(compact(n,*map(Q,seed[1])))
    B=sp.Matrix.hstack(*(sp.Matrix(c) for c in cols))
    assert B.shape==(n+1,n+1) and B.det()!=0
    r=2*f-1
    target=sp.Matrix([comb(n,j)*r**j for j in range(n+1)])
    w=B.inv()*target
    assert min(w)>0 and sum(w)==1 and B*w==target
    assert 4<(2*f)**n<5
    e=((1+r)**n+(1-r)**n)/2-1
    o=((1+r)**n-(1-r)**n)/2
    assert Q(3,2)<e<Q(8,5) and o*o>24*(2-e)*(e-1)
    # Direct sign test of previously proved unique diagonal cutoff.
    ub=Q(DATA[str(n)]["upper_rational"])
    assert (2*ub)**n>5 and ub-f<Q(DATA[str(n)]["gap_bound"])
    norm=max(sum(abs(x) for x in B.inv().row(i)) for i in range(n+1))
    rho=Q(1,10**14)
    # For |delta F|<=rho, moment change bounded by 2rho*n*2^(n-1)
    assert r+2*rho<1 and norm*2*rho*n*2**(n-1)<min(w)
    print(f"n={n} F={float(f):.10f} min weight={float(min(w)):.9g} gap<{float(ub-f):.9g}; equal-F positive box radius {float(rho):.1g}")
    print("weights", [float(x) for x in w])
    return w
for n0,case in DATA.items():
    solve(int(n0),Q(case["F"]),case["seeds"])
print("PASS: all exact rational certificates, Pauli checks, parity and Bell bounds.")

def mask_moments(n,seed):
    R=[Q(1)]+[Q(0)]*((1<<n)-1)
    if seed[0]=='d':
        words=seed[1];a=list(map(Q,seed[2]));D=sum(x*x for x in a)
        for i,j in combinations(range(5),2): R[words[i]^words[j]]+=2*a[i]*a[j]/D
    else:
        s,a,c=map(Q,seed[1]);D=a*a+2+2*c*c
        d={0:a,1:(1+s)/2,2:(1+s)/2,3:c,4:c,5:(1-s)/2,6:(1-s)/2}
        off={(1,5):1,(5,1):1,(2,6):-1,(6,2):-1}
        B=[Q(0)]*8
        for word in product(range(4),repeat=3):
            z,v=Q(0),Q(0);mask=0
            for i,ch in enumerate(word):
                if ch:mask|=1<<(2-i)
            for x in range(8):
                y=x;phase=0
                for i,ch in enumerate(word):
                    bit=(x>>(2-i))&1
                    if ch in (1,2):y^=1<<(2-i)
                    if ch==2:phase+=1+2*bit
                    if ch==3:phase+=2*bit
                phase%=4
                if phase%2:continue
                sg=1 if phase==0 else -1
                if x==y:z+=sg*d.get(x,0)
                else:v+=sg*Q(off.get((x,y),0),2)
            B[mask]+=z*z+v*v*(1-s*s)
        assert sum(B)==8*D
        for u in range(8):R[u]=sum((-1)**((u&t).bit_count())*B[t] for t in range(8))/(8*D)
    assert max(map(abs,R))<=1
    return R

# Independent exact test of a neighborhood of asymmetric products.
# Finite coordinate-permutation orbits give positive equal-F weights.
# A full-rank submatrix permits correction of every individual mask.
# SciPy is used only to propose a basis and approximate inverse; all
# inequalities below are exact Fraction arithmetic, so no trust in the
# numerical inverse or pivot selection is required.
from itertools import permutations
import numpy as np
from scipy.linalg import qr
def asymmetric(n,case):
    f=Q(case["F"]);r=2*f-1;seeds=case["seeds"]
    L=1<<n
    w=solve(n,f,seeds)
    cols=[];weights=[]
    for j,seed in enumerate(seeds):
        R=mask_moments(n,seed)
        expected=diagonal(n,seed[1],list(map(Q,seed[2]))) if seed[0]=='d' else compact(n,*map(Q,seed[1]))
        assert [sum(R[u] for u in range(L) if u.bit_count()==k) for k in range(n+1)]==expected
        orbit=set()
        for p in permutations(range(n)):
            R2=[Q(0)]*L
            for u in range(L):
                v=sum(1<<p[i] for i in range(n) if u>>i&1)
                R2[v]=R[u]
            orbit.add(tuple(R2))
        orbit=sorted(orbit);cols.extend(orbit);weights.extend([Q(w[j])/len(orbit)]*len(orbit))
    assert sum(weights)==1
    assert [sum(t*c[i] for t,c in zip(weights,cols)) for i in range(L)]==[r**i.bit_count() for i in range(L)]
    A=np.array(cols,dtype=float).T*np.array(weights,dtype=float)[None,:]
    _,_,piv=qr(A,pivoting=True,mode='economic')
    ix=list(piv[:L])
    B=[[weights[i]*x for x in cols[i]] for i in ix] # weighted columns
    U=np.linalg.inv(A[:,ix])
    # Inverse certification: ||I-U B||_infty<1/2 -> ||B^-1||<=2||U||.
    C=[[Q(str(round(float(x),10))) for x in row] for row in U]
    error=max(sum(abs(Q(i==j)-sum(C[i][k]*B[j][k] for k in range(L))) for j in range(L)) for i in range(L))
    assert error<Q(1,2)
    bound=2*max(sum(abs(x) for x in row) for row in C)
    rho=Q(1,10**(n+8))
    assert r+2*rho<1
    fmin=f-rho; rr=2*fmin-1
    e=((1+rr)**n+(1-rr)**n)/2-1; o=((1+rr)**n-(1-rr)**n)/2
    assert (2*fmin)**n>4 and e>Q(3,2) and e<Q(8,5) and o*o>24*(2-e)*(e-1)
    assert bound*2*n*rho<1
    print(f"asymmetric n={n}: {len(cols)} orbit columns, full rank {L}, inverse bound {float(bound):.6g}, radius {float(rho):.1g}")
for n0,case in DATA.items():asymmetric(int(n0),case)
