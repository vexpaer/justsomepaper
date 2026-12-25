#!/usr/bin/env python3
"""Exact residual Smith and CRT coset control for two-prime Tate boxes."""
from itertools import product
from math import lcm, prod
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

rng = Random(20261225)
snfs = support_checks = signs = subset_checks = 0

def crt(x,y,P,Q):
    return (x + P*((y-x)*pow(P,-1,Q)%Q))%(P*Q)

def smith(A):
    global snfs
    snfs += 1
    D=smith_normal_form(Matrix(A),domain=ZZ)
    return [abs(int(D[i,i])) for i in range(min(D.shape))]

def rank_mod(A,p):
    A=[list(map(lambda x:x%p,row)) for row in A]
    r=0
    for j in range(len(A[0])):
        pivot=next((i for i in range(r,len(A)) if A[i][j]),None)
        if pivot is None: continue
        A[r],A[pivot]=A[pivot],A[r]
        inv=pow(A[r][j],-1,p)
        A[r]=[(x*inv)%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j]
            A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return r

def actual_matrix(p,q,a,b,rows,cols):
    """Rows (x1,x2,y1,y2); columns (i,j,center). Test actual X[n] in X[L]."""
    global support_checks
    P,Q=p**a,q**b; n=P*Q
    slopes=[p**i*q**j for i,j,c in cols]
    L=n*lcm(*slopes) # slope one from singleton columns does not change the lcm
    def embed(v):
        return (L//n*crt(v[0],v[2],P,Q),L//n*crt(v[1],v[3],P,Q))
    out=[]
    for u in rows:
        uX=embed(u); line=[]
        for (i,j,c),s in zip(cols,slopes):
            cX=embed(c)
            z=int((uX[0]-cX[0])%(L//s)==0 and (uX[1]-cX[1])%(L//s)==0)
            expected=int(all((u[t]-c[t])%(p**(a-i) if t<2 else q**(b-j))==0 for t in range(4)))
            assert z==expected
            assert all((n*v)%L==0 for v in (*uX,*cX))
            line.append(z);support_checks+=1
        out.append(line)
    return out

def gadget(p,q,a,b,m,offset=0):
    assert a>=m and b>=m
    center=(offset,0,0,0)
    def X(i):return 0 if not i else p**(a-i)
    def Y(i):return 0 if not i else q**(b-i)
    rows=[(offset+X(i),0,Y(m-i),0) for i in range(m+1)]+[center]
    cols=[(i,m-i,center) for i in range(m+1)]+[(m,m,center)]
    return rows,cols

# Published explicit n=36 (second coordinate zero).
rows=[(3,0,6,0),(0,0,5,0),(2,0,0,0),(0,0,6,0)]
cols=[(2,0,(0,0,6,0)),(0,2,(0,0,0,0)),(1,1,(0,0,0,0)),(2,2,(0,0,0,0))]
E=actual_matrix(2,3,2,2,rows,cols)
assert E==[[1,0,0,1],[0,1,0,1],[0,0,1,1],[1,1,1,1]]
assert smith(E)==[1,1,1,2]
assert [rank_mod(E,p) for p in [2,3,5,7,11]]==[3,4,4,4,4]
# Check actual supports for all 1,296 points, not only private points.
allrows=list(product(range(4),range(4),range(9),range(9)))
full=actual_matrix(2,3,2,2,allrows,cols)
assert [sum(r[j] for r in full) for j in range(4)]==[16,81,36,1296]
assert len(set(allrows)-set(rows))==1292
print('n=36: 1292 singleton pivots + residual Smith',smith(E))


# Common-multiplier lift: actual points in X[nt] corresponding to each
# quotient row, all t^2 representatives, and each box X[ts].
lift_checks=0
n=36
for t in [2,3,5,7]:
    L=t*n*n
    for r,u in enumerate(rows):
        u0=(crt(u[0],u[2],4,9),crt(u[1],u[3],4,9))
        for v,w in product(range(t),repeat=2):
            x=(L//(n*t)*(u0[0]+n*v),L//(n*t)*(u0[1]+n*w))
            for j,(i,h,c) in enumerate(cols):
                slope=2**i*3**h
                c0=(crt(c[0],c[2],4,9),crt(c[1],c[3],4,9))
                cx=tuple(L//(n*t)*y for y in c0)
                got=int(all((x[z]-cx[z])%(L//(t*slope))==0 for z in range(2)))
                assert got==E[r][j]
                lift_checks+=1
print(f'PASS: {lift_checks} actual common-multiplier lifted membership comparisons')

# A normalized staircase in arbitrary exponents and prime pairs.
for p,q in [(2,3),(2,5),(3,7),(5,11),(7,2)]:
    for m in range(2,17):
        for a,b in [(m,m),(m+1,m+2)]:
            R,C=gadget(p,q,a,b,m)
            D=actual_matrix(p,q,a,b,R,C)
            k=m+1
            assert D==[[int(i==j or i==k or j==k) for j in range(k+1)] for i in range(k+1)]
            assert smith(D)==[1]*k+[m]
            for ell in [2,3,5,7,11]:
                assert rank_mod(D,ell)==k+int(m%ell!=0)
# Direct sums on disjoint cosets: offsets differ modulo p^t.
for p,q in [(2,3),(3,5),(5,7)]:
    for ms in [(2,2),(2,3),(2,4),(4,6,9),(2,2,3,5),(5,7,11,13)]:
        h=max(ms);t=0
        while p**t<len(ms):t+=1
        a,b=h+t,h
        R,C=[],[]
        for offset,m in enumerate(ms):
            r,c=gadget(p,q,a,b,m,offset);R+=r;C+=c
        D=actual_matrix(p,q,a,b,R,C)
        assert len(R)==len(set(R))
        at=0
        for m in ms:
            width=m+2
            assert all(D[i][j]==0 for i in range(at,at+width) for j in range(len(C)) if not at<=j<at+width)
            at+=width
        expected=smith(Matrix.diag(*ms).tolist())
        actual=smith(D)
        assert [v for v in actual if v!=1]==[v for v in expected if v!=1]
        for ell in [2,3,5,7,11]:
            assert rank_mod(D,ell)==len(D)-sum(m%ell==0 for m in ms)

# Construct both laminar-family matchings independently for random row restrictions.
# Here A is a depth-a p-power factor, B consists of q^2 singleton labels.
def check_signing(p,q,a,U):
    global signs,subset_checks
    P=p**a;B=q*q
    # Rows are (x1,x2,y); build both sets of nested restrictions.
    F=[[],[]]
    for d in range(a+1):
        mod=p**d
        groups={}
        for idx,(x1,x2,y) in enumerate(U):
            key=x1%mod,x2%mod
            groups.setdefault(key,[]).append(idx)
        F[0].extend(groups.values())
        groups={}
        for idx,(x1,x2,y) in enumerate(U):
            key=x1%mod,x2%mod,y
            groups.setdefault(key,[]).append(idx)
        F[1].extend(groups.values())
    adj=[[] for _ in U]
    for fam in F:
        used=set()
        for node in sorted(fam,key=len):
            unpaired=[i for i in node if i not in used]
            for j in range(0,len(unpaired)-1,2):
                r,s=unpaired[j:j+2];used.update((r,s))
                adj[r].append(s);adj[s].append(r)
    sg=[0]*len(U)
    for i in range(len(U)):
        if sg[i]:continue
        sg[i]=1;stack=[i]
        while stack:
            j=stack.pop()
            for k in adj[j]:
                if sg[k]:assert sg[k]==-sg[j]
                else:sg[k]=-sg[j];stack.append(k)
    for fam in F:
        for node in fam:
            assert abs(sum(sg[i] for i in node))<=1
            signs+=1
    subset_checks+=1

for p,q,a in [(2,3,1),(2,3,2),(2,3,3),(3,2,2),(3,5,3)]:
    P=p**a; universe=list(product(range(P),range(P),range(q*q)))
    for j in range(250):
        k=rng.randint(1,min(len(universe),180))
        check_signing(p,q,a,rng.sample(universe,k))
print(f'PASS: {snfs} exact Smith computations, {support_checks} actual CRT support comparisons, {subset_checks} two-laminar row restrictions, {signs} signed set sums')
