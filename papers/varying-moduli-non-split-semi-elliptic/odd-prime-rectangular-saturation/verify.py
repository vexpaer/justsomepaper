#!/usr/bin/env python3
"""Exact odd-prime lattice compression and Tate cycle replay audit."""
from random import Random
from collections import Counter
from math import prod,isqrt
from sympy import Matrix,zeros,eye,ZZ,prime,factorint
from sympy.matrices.normalforms import smith_normal_form,hermite_normal_form
R=Random(202612260118);counts=Counter()
def snf(A):
    S=smith_normal_form(A,domain=ZZ)
    return tuple(abs(int(S[i,i])) for i in range(min(S.shape)) if abs(int(S[i,i]))>1)
def source_matrix(P,X,local):
    xi={x:i for i,x in enumerate(X)}; labels=[]
    for f,(bs,ys,pts) in enumerate(local):labels += [(f,'b',d) for d in bs]+[(f,'y',y) for y in ys]
    li={label:i+len(X) for i,label in enumerate(labels)}; rows=[]
    for f,(bs,ys,pts) in enumerate(local):
        assert len(pts)==len(set(pts))
        for x,y in pts:
            row=[0]*(len(X)+len(labels));d=x//P
            if x in xi:row[xi[x]]=1
            if d in bs:row[li[(f,'b',d)]]=-1
            if y in ys:row[li[(f,'y',y)]]=1
            rows.append(row)
    return Matrix(rows)

def unit_reduce(A,r):
    a=[list(row) for row in A.tolist()]
    while a and len(a[0])>r:
        j=len(a[0])-1; i=next(i for i,row in enumerate(a) if abs(row[j])==1)
        pivot=a.pop(i)
        for row in a:
            q=row[j]*pivot[j]
            for h in range(j):row[h]-=q*pivot[h]
            row.pop()
    return Matrix(a) if a else zeros(0,r)

def contracted(P,X,local):
    xi={x:i for i,x in enumerate(X)}; cores=[]; taus=[]
    for bs,ys,pts in local:
        vi={b:i+1 for i,b in enumerate(bs)}; piv={y:next(x for x,y0 in pts if y==y0) for y in ys}
        edges=[]; labels=[]
        for x,y in pts:
            if piv.get(y)==x and y in piv:continue
            v=vi.get(x//P,0); w=vi.get(piv[y]//P,0) if y in piv else 0
            z=[0]*len(X)
            if x in xi:z[xi[x]]+=1
            if y in piv and piv[y] in xi:z[xi[piv[y]]]-=1
            edges.append((v,w));labels.append(z)
        Z=Matrix(labels) if labels else zeros(0,len(X))
        if not edges:assert not bs;continue
        c,tau=cycle_data(len(bs)+1,edges,Z);cores.append(c);taus.append(tau)
    C=Matrix.vstack(*cores) if cores else zeros(0,len(X))
    return C, prod(taus)

def realize_row(P,row,X,jitter=True):
    active=[i for i,a in enumerate(row) if a]
    assert active
    bs=[X[i]//P for i in active]; ys=list(range(1,len(active))); pts=[]
    for t,i in enumerate(active):
        x=X[i]; anchor=(x//P+1)*P-1
        if row[i]<0:x,anchor=anchor,x
        pts.extend([(x,t),(anchor,(t+1)%len(active))])
    # Half the time make an ungrounded ordinary alternating cycle with
    # one extra tree edge to the omitted right leaf.
    if jitter and R.randrange(2):
        ys=[0]+ys;pts.append(((bs[0]+1)*P-1,len(active)))
    R.shuffle(pts)
    return bs,ys,pts


def rank2(cols,s):
    piv={}
    for col in cols:
        x=sum((int(col[i])%2)<<i for i in range(s))
        while x:
            k=x.bit_length()-1
            if k in piv:x^=piv[k]
            else:piv[k]=x;break
    return len(piv)
def audit(A, replayer=None):
    target=hermite_normal_form(A.T);s=target.cols;r=A.cols
    if not s:return
    rows=list(target.T.rref()[1]);basis=target[rows,:]
    C=basis.inv()*A[:,rows].T
    assert target*C==A.T and all(x.q==1 for x in C)
    C=C.applyfunc(int)
    assert hermite_normal_form(C)==eye(s)
    ids=list(range(A.rows))
    for i in ids[:]:
        cand=[j for j in ids if j!=i]
        if hermite_normal_form(C[:,cand])==eye(s):ids=cand
    # Essential generating set in coordinates of W, independently test all deletions.
    assert hermite_normal_form(C[:,ids])==eye(s)
    for i in ids:assert hermite_normal_form(C[:,[j for j in ids if j!=i]])!=eye(s)
    B=[]
    for i in ids:
        if rank2([C[:,j] for j in B+[i]],s)>len(B):B.append(i)
    assert len(B)==s
    d=abs(int(C[:,B].det()));assert d%2==1 and d>=1
    # Any row omitted from B has finite nontrivial odd deletion index;
    # use a chosen prime witness and independently verify mod-p rank loss.
    w=Counter()
    for i in ids:
        if i in B:continue
        H=hermite_normal_form(C[:,[j for j in ids if j!=i]])
        det=abs(int(H.det()));assert det>1 and det%2==1 and d%det==0
        p=min(factorint(det));assert p>2;w[p]+=1
        # Gaussian elimination mod p over rows of coordinate matrix.
        mat=[[int(x)%p for x in row] for row in C[:,[j for j in ids if j!=i]].T.tolist()]
        rr=0
        for l in range(s):
            k=next((k for k in range(rr,len(mat)) if mat[k][l]),None)
            if k is None:continue
            mat[rr],mat[k]=mat[k],mat[rr];a=pow(mat[rr][l],-1,p)
            mat[rr]=[(x*a)%p for x in mat[rr]]
            for k in range(rr+1,len(mat)):
                a=mat[k][l];mat[k]=[(x-a*y)%p for x,y in zip(mat[k],mat[rr])]
            rr+=1
        assert rr<s
    assert sum(w.values())==len(ids)-s
    assert all(v<=s for v in w.values())
    assert d%prod(p**v for p,v in w.items())==0
    # Squared norm Hadamard bound on selected physical rows, not coordinate rows.
    norms=[sum(int(x)**2 for x in A[i,:]) for i in B]
    assert d*d<=prod(norms)
    if replayer:
        P,X=replayer
        replay=unit_reduce(source_matrix(P,X,[realize_row(P,list(A[i,:]),X,False) for i in ids]),r)
        assert hermite_normal_form(replay.T)==target and snf(replay)==snf(A)
        counts['actual_rectangular_replays']+=1
        counts['actual_witness_rows']+=sum(w.values())
    counts['lattices']+=1;counts['odd_basis_checks']+=1;counts['witness_rows']+=sum(w.values());counts['nontrivial_extra_sets']+=bool(w)
    counts['essential_deletions']+=len(ids)
    return len(ids),s,d,w
def cutoff(P):
    u=P*P;D=2*P+2;M=1;k=0
    while (M*int(prime(k+2)))**2<=D:
        k+=1;M*=int(prime(k+1))
    q=int(prime(k+2));lo,hi=0,u
    # P^2 repeated copies of each odd prime. Compare integers only.
    limit=D**u;base=M**(2*u)
    while lo+1<hi:
        j=(lo+hi)//2
        if base*q**(2*j)<=limit:lo=j
        else:hi=j
    assert base*q**(2*lo)<=limit<base*q**(2*(lo+1))
    return (k+1)*u+lo,k,lo
for P in [4,9,25,49,121,169,289,529]:
    val,k,j=cutoff(P);print('P',P,'new threshold',val,'complete odd-prime layers',k,'partial',j)
    assert val<=P*P+( (2*P+2)**(P*P) ).bit_length()//2
    counts['exact_cutoffs']+=1
# Random short integer matrices (including rank deficient).
for trial in range(250):
    r=R.randint(1,7);n=R.randint(1,r+8)
    rows=[[R.randint(-6,6) for _ in range(r)] for _ in range(n)]
    if trial%4==0 and r>1:
        for row in rows:row[-1]=row[0]
    audit(Matrix(rows))
# Construct irredundant diagonal examples saturating the odd prime witness budget.
for s in range(1,6):
    for qs in [[2,3],[2,3,5],[2,3,5,7],[2,3,5,7,11]]:
        M=prod(qs);rows=[]
        for i in range(s):
            for p in qs:
                rows.append([M//p if i==j else 0 for j in range(s)])
        n,rank,d,w=audit(Matrix(rows))
        assert n==s*len(qs) and rank==s and d==(M//2)**s
        assert w==Counter({p:s for p in qs if p!=2})
        counts['sharp_abstract_examples']+=1
# Actual signed simple-cycle rows physically realized in the Tate model.
for P in [4,9,25]:
    for trial in range(60):
        r=R.randint(2,min(P,9));X=[d*P for d in range(r)]
        rows=[]
        for j in range(R.randint(1,r+9)):
            row=[R.choice([-1,0,1]) for _ in X]
            if any(row):rows.append(row)
        if rows:
            out=audit(Matrix(rows),(P,X))
            if out:assert out[0]<=cutoff(P)[0]
# Actual odd-index nontrivial witness in a signed ±1 lattice:
# determinant 3 mod 2, plus a unit vector; replay exact.
A=Matrix([[1,1,0],[0,1,1],[1,-1,1],[1,0,0]])
audit(A,(4,[0,4,8]))
print('ALL PASS',dict(counts))

