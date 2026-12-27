#!/usr/bin/env python3
"""Exact tests of endpoint-cycle projection, grid elimination, and lattice compression."""
from random import Random
from collections import Counter
from itertools import combinations
from math import comb, prod
from sympy import Matrix, zeros, eye, ZZ
from sympy.matrices.normalforms import smith_normal_form, hermite_normal_form
R=Random(202612251918)
counts=Counter()

def snf(A):
    S=smith_normal_form(A,domain=ZZ)
    return tuple(abs(int(S[i,i])) for i in range(min(S.shape)) if abs(int(S[i,i]))>1)

def cycle_data(v, edges, Z, enumerate_tree=False):
    m=len(edges); t=m-v+1; assert t>=0 and Z.rows==m
    D=zeros(v,m)
    par=list(range(v))
    def find(x):
        while par[x]!=x:x=par[x]
        return x
    tree=[]; extra=[]
    for j,(u,w) in enumerate(edges):
        D[u,j]+=1;D[w,j]-=1
        a,b=find(u),find(w)
        if a!=b:par[a]=b;tree.append(j)
        else:extra.append(j)
    assert len(tree)==v-1 and len(extra)==t
    D0=D[1:,:]; Dt=D0[:,tree]
    assert abs(Dt.det())==1
    B=zeros(t,m)
    if t:
        H=-Dt.inv()*D0[:,extra] if v>1 else zeros(0,t)
        for i,j in enumerate(extra):B[i,j]=1
        for i,j in enumerate(tree):
            for k in range(t): B[k,j]=H[i,k]
        assert D*B.T==zeros(v,t)
        gram=B*B.T; tau=gram.det(); P=B.T*gram.inv()*B
    else:tau=1;P=zeros(m,m)
    assert tau==(D0*D0.T).det()
    if enumerate_tree:
        total=0
        for S in combinations(range(m),v-1):total+=abs(D0[:,list(S)].det())
        assert total==tau;counts['explicit_tree_subset_checks']+=comb(m,v-1)
    assert P*P==P and P.T==P and P.trace()==t
    if v>1: assert P==eye(m)-D0.T*(D0*D0.T).inv()*D0
    else: assert P==eye(m)
    for e,(u,w) in enumerate(edges):
        for f,(a,b) in enumerate(edges[:e]):
            for z in {u,w}&{a,b}:
                if u!=w and a!=b:
                    sign=(1 if z==u else -1)*(1 if z==a else -1)
                    assert sign*P[e,f]<=0
                    counts['endpoint_pair_inequalities']+=1
    for j in range(Z.cols):
        col=Z[:,j]; nz=[i for i in range(m) if col[i]]
        assert (col.T*P*col)[0]<=sum(P[i,i] for i in nz)
        counts['label_projection_inequalities']+=1
    assert (Z.T*P*Z).trace()<=2*t
    assert tau<=comb(m,t)
    counts['rational_projectors']+=1
    return B*Z, int(tau)

# Random connected endpoint-labeled multigraphs with loops, parallel edges,
# missing endpoints, and repeated symbols. Independent spanning-tree cofactors.
for trial in range(250):
    v=R.randint(1,8); edges=[(i,R.randrange(i)) for i in range(1,v)]
    edges += [(R.randrange(v),R.randrange(v)) for _ in range(R.randint(0,10))]
    R.shuffle(edges); Z=zeros(len(edges),3*v)
    for i,(u,w) in enumerate(edges):
        if R.randrange(4):Z[i,3*u+R.randrange(3)]+=1
        if R.randrange(4):Z[i,3*w+R.randrange(3)]-=1
    cycle_data(v,edges,Z,trial<30 and comb(len(edges),v-1)<1500)

# Point presentations, independent right-strip contraction and unit pivoting.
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

for P,Q in [(4,9),(9,25),(25,49)]:
    for trial in range(40):
        r=R.randint(2,min(P,8)); X=[d*P for d in range(r)]
        rows=[[R.choice([-1,1]) for i in X] for j in X]
        # Pack several disjoint simple cycles in the same F where the
        # rows' supports are disjoint; otherwise use one F each.
        if trial%4==0:
            rows=[[0]*r for _ in range(r)]
            for j in range(r):rows[j][j]=1
            by=[]
            for j,row in enumerate(rows):
                b,y,p=realize_row(P,row,X,False);by.extend([(x,yy+j) for x,yy in p])
            local=[(list(range(r)),[],by)]
        else:local=[realize_row(P,row,X) for row in rows]
        A=source_matrix(P,X,local); E=unit_reduce(A,r); C,tau=contracted(P,X,local)
        assert E.rows==C.rows==r
        assert abs(E.det())==abs(C.det())==abs(Matrix(rows).det())
        assert snf(E)==snf(C)==snf(Matrix(rows))
        det=abs(C.det());assert det**2<=2**r*tau
        assert tau<=comb((P+1)*Q+r-1,r)
        counts['square_grid_comparisons']+=1;counts['nonsingular_grid_comparisons']+=bool(det)
        if A.rows<=20:assert abs(A.det())==det;counts['direct_full_determinants']+=1

# Rectangular lattice selection: HNF independently tests exact span equality,
# while direct replay and Smith factors check preservation beyond row rank.
for P in [4,9,25]:
    for trial in range(45):
        r=R.randint(2,min(P,8)); X=[d*P for d in range(r)]
        rows=[]
        for _ in range(R.randint(1,r+8)):
            row=[R.choice([-1,0,1]) for _ in X]
            if any(row):rows.append(row)
        if not rows:continue
        A=Matrix(rows); rank=A.rank()
        ids=list(A.T.rref()[1]); assert len(ids)==rank
        initial=A[ids,:]; target=hermite_normal_form(A.T); current=hermite_normal_form(initial.T)
        # Index of initial lattice in target lattice (same rational span).
        assert target.cols==rank; rr=list(target.T.rref()[1]); I=target[rr,:].inv()*current[rr,:]; index=abs(I.det())
        assert all(v.q==1 for v in I) and index>=1
        added=0
        for i in range(A.rows):
            test=hermite_normal_form(A[ids+[i],:].T)
            if test!=current:
                ids.append(i); current=test;added+=1
        assert current==target and 2**added<=index
        assert index**2<=(2*P+2)**rank
        L=[realize_row(P,rows[i],X) for i in ids]
        replay=unit_reduce(source_matrix(P,X,L),r)
        assert hermite_normal_form(replay.T)==target and snf(replay)==snf(A)
        # Pick a maximal rank minor, append point-column identity on omitted
        # rows in this reduced presentation, and verify determinant/torsion.
        jc=list(A.rref()[1]); ir=list(A[:,jc].T.rref()[1]); minor=A[ir,jc]
        augmented=A[:,jc].row_join(eye(A.rows)[:,[i for i in range(A.rows) if i not in ir]])
        assert abs(augmented.det())==abs(minor.det())
        assert abs(minor.det())%prod(snf(A))==0
        counts['rectangular_exact_lattice_replays']+=1;counts['extra_rows_needed']+=added
        counts['rectangular_augmentation_checks']+=1

for k,v in counts.items():print(k,v)
print('PASS')
