from collections import Counter, defaultdict
from itertools import product
from math import prod
import sys
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
sys.set_int_max_str_digits(0)

def groups(b,k):
    ans=[k]*(b//k);r=b%k
    for j in range(k.bit_length()-2,-1,-1):
        if (r>>j)&1:ans.append(1<<j)
    assert sum(ans)==b and max(ans)==k
    return ans

def pm(a,b):return -1 if (a&b).bit_count()%2 else 1

def make(p,q,K,t,fullcheck=False):
    P,Q=p*p,q*q;n=P*Q
    assert p<q and K>=2 and K&(K-1)==0 and K<=P//2 and t<=P-1 and 2*t*K<=Q
    ks=groups(P//2,K);m=t*sum(ks);r=2*m
    # Each strip is identified by a physical CRT residue pair mod P.
    coord=lambda base,b,l:(b%base+base*(l%base),b//base+base*(l//base))
    left={};anchors={};pool={};labels=[]
    h=0
    for g,k in enumerate(ks):
        pool[g]=(list(range(h,h+k)),list(range(h+k,h+2*k)));h+=2*k
        for u in pool[g][0]+pool[g][1]:anchors[u]=coord(p,u,0)
        for j in range(t):
            for a in range(k):
                labels.append((g,j,a))
    assert len(labels)==m and len(set(labels))==m
    index={l:i for i,l in enumerate(labels)}
    for i,(g,j,a) in enumerate(labels):
        left[i]=coord(p,pool[g][0][a],j+1)
        left[i+m]=coord(p,pool[g][1][a],j+1)
    # Actual schedule: first bank, nonclosing second bank, common closing block.
    batches=defaultdict(list)
    rows_expected=[]
    for i,(g,j,a) in enumerate(labels):
        k=ks[g];hidx=j*k+a
        row={index[(g,j,b)]:pm(a,b) for b in range(k)}
        row[i+m]=-1
        batches[hidx].append(row);rows_expected.append(row)
        row2={m+index[(g,j,b)]:pm(b,a) for b in range(k)}
        row2[(i+1)%m]=-1
        closing=(j==t-1 and a==k-1)
        if closing:slot=2*t*K-1
        else:slot=t*K+hidx
        batches[slot].append(row2);rows_expected.append(row2)
    assert max(batches)<Q and len(rows_expected)==r
    # Coordinates are actual cosets of slopes Q,P,pq.
    crt=lambda a,b:(a+P*((b-a)*pow(P,-1,Q)%Q))%n
    def phys(x,y):return tuple(crt(a,b) for a,b in zip(x,y))
    def block(x):return (x[0]%p)+p*(x[1]%p)
    def bblock(y):return (y[0]%q)+q*(y[1]%q)
    selected={(Q,left[i][0],left[i][1]):i for i in range(r)}
    nextvar=r;all_points=set();result=[];raw_checks=0;nnz=0;local_pivots=0;support_checks=0
    for slot,rows in sorted(batches.items()):
        assigned=set();offset=0;retained=[];locals_=[]
        expected_batch=[]
        for row in rows:
            ids=sorted(row);h=len(ids);assert h>=2
            bs=[block(left[i]) for i in ids]
            assert len(set(bs))==h and not assigned.intersection(bs)
            assigned.update(bs);ys=[coord(q,slot,offset+j) for j in range(h)];offset+=h
            assert offset<=P<Q
            # choose boxes and all but one right strip inside each cycle
            for y in ys[1:]:
                key=(P,y[0],y[1]);assert key not in selected
                selected[key]=nextvar;locals_.append(nextvar);nextvar+=1
            for j,(i,d) in enumerate(zip(ids,bs)):
                x0=anchors[d];x1=left[i]
                assert x0!=x1 and block(x0)==d and block(x1)==d
                b=phys(x1,ys[j]);key=(p*q,b[0]%(p*q),b[1]%(p*q));assert key not in selected
                selected[key]=nextvar;locals_.append(nextvar);nextvar+=1
                if row[i]<0:x1,x0=x0,x1
                retained.extend([phys(x1,ys[j]),phys(x0,ys[(j+1)%h])])
            expected_batch.append(row)
        assert len(retained)==len(set(retained)) and not all_points.intersection(retained)
        all_points.update(retained)
        # Independent congruence reconstruction, not generated support equations.
        local_selected=[(key,v) for key,v in selected.items() if v in set(locals_)] if fullcheck else []
        lhs=[(key,v) for key,v in selected.items() if v<r] if fullcheck else []
        matrix=[]
        for z in retained:
            rowz={}
            for slope in (Q,P,p*q):
                mod=n//slope
                key=(slope,z[0]%mod,z[1]%mod)
                if key in selected:rowz[selected[key]]=1
            if fullcheck:
                brute={v:1 for (s,c,d),v in lhs+local_selected if (z[0]-c)%(n//s)==0 and (z[1]-d)%(n//s)==0}
                assert rowz==brute
                raw_checks+=len(lhs)+len(local_selected)
            nnz+=len(rowz);support_checks+=3
            matrix.append(rowz)
        # Eliminate local variables by finding unit entries in the raw incidence.
        for l in reversed(locals_):
            pivot=next((i for i,row in enumerate(matrix) if abs(row.get(l,0))==1),None)
            assert pivot is not None
            piv=matrix.pop(pivot);pv=piv[l]
            for row in matrix:
                c=row.get(l,0)
                if c:
                    for v,x in piv.items():
                        row[v]=row.get(v,0)-c*pv*x
                        if row[v]==0:del row[v]
            local_pivots+=1
        canon=lambda row:tuple(sorted((v,c*(1 if row[min(row)]>0 else -1)) for v,c in row.items()))
        assert Counter(map(canon,matrix))==Counter(map(canon,expected_batch))
        result.extend(matrix)
    assert len(all_points)==nextvar and len(all_points)<=n*n
    assert len(result)==r
    # Classify each actual reduced row.  First equations have one U and k X;
    # second have one X and k U. For k=1 use exact expected-row orientation.
    lookup=defaultdict(list)
    for row in result:
        key=tuple(sorted((v,c*(1 if row[min(row)]>0 else -1)) for v,c in row.items()))
        lookup[key].append(row)
    def take(expected):
        sgn=1 if expected[min(expected)]>0 else -1
        key=tuple(sorted((v,sgn*c) for v,c in expected.items()))
        row=lookup[key].pop()
        if row[min(expected)]!=expected[min(expected)]:row={v:-c for v,c in row.items()}
        assert row==expected
        return row
    first=[];second=[]
    for i,(g,j,a) in enumerate(labels):
        k=ks[g]
        row={index[(g,j,b)]:pm(a,b) for b in range(k)};row[i+m]=-1
        first.append(take(row))
        row2={m+index[(g,j,b)]:pm(b,a) for b in range(k)};row2[(i+1)%m]=-1
        second.append(take(row2))
    assert all(not v for v in lookup.values())
    if r<=200:
        M=sp.zeros(r,r)
        for a,row in enumerate(first+second):
            for b,c in row.items():M[a,b]=c
        Dsmith=smith_normal_form(M,domain=ZZ)
        diag=[abs(Dsmith[i,i]) for i in range(r)]
    else:diag=None
    # Integer elimination U_i=-1, realized row matrix -> actual D-S.
    transformed=[]
    for i,row0 in enumerate(second):
        row=dict(row0)
        for j,c in list(row0.items()):
            if j>=m:
                for v,b in first[j-m].items():
                    row[v]=row.get(v,0)+c*b
                    if row[v]==0:del row[v]
        k=ks[labels[i][0]]
        target={i:k,(i+1)%m:-1}
        assert row==target
        transformed.append(row)
    # Independently perform remaining recurrence elimination.
    relation=sp.Integer(1)
    for i,row in enumerate(transformed):
        relation*=row[i]
    N=int(relation-1)
    assert N==prod(k**(t*k) for k in ks)-1 and N>0
    if diag is not None:assert diag==[1]*(r-1)+[N]
    # Direct exact unit-pivot recurrence for the last relation, independently from product.
    last=dict(transformed[-1])
    for i in range(m-2,-1,-1):
        a=last.pop(i+1,0)
        if a:last[i]=last.get(i,0)+a*transformed[i][i]
    assert last=={0:N}
    # Extra modular ranks: direct Gaussian on small reduced matrices, any prime
    # dividing N must give corank one, others zero.
    mranks=0
    if r<=100:
        for mod in (2,3,5,7,11,13):
            A=[[row.get(j,0)%mod for j in range(r)] for row in first+second];rank=0
            for col in range(r):
                s=next((z for z in range(rank,r) if A[z][col]),None)
                if s is None:continue
                A[rank],A[s]=A[s],A[rank]
                inv=pow(A[rank][col],-1,mod)
                A[rank]=[z*inv%mod for z in A[rank]]
                for z in range(rank+1,r):
                    a=A[z][col]
                    if a:A[z]=[(x-a*y)%mod for x,y in zip(A[z],A[rank])]
                rank+=1
            assert rank==r-int(N%mod==0);mranks+=1
    return dict(p=p,q=q,K=K,t=t,groups=ks,non_singletons=nextvar,retained=len(all_points),blocks=len(batches),bits=N.bit_length(),modular_rank_checks=mranks,direct_smith=diag is not None,raw_congruence_checks=raw_checks,sparse_incidence_checks=support_checks,unit_pivots=local_pivots+r//2+m-1,nonzeros=nnz)

if __name__=='__main__':
    cases=[(2,3,2,1),(2,3,2,2),(2,5,2,3),(3,5,2,1),(3,5,2,6),(3,5,4,3),(3,7,2,8),(3,7,4,6),(3,11,4,8),(5,7,2,12),(5,11,2,24),(5,23,8,24),(7,11,2,30),(7,23,4,48),(7,31,8,48),(11,37,4,120),(11,83,16,120)]
    totals=Counter()
    for i,(p,q,k,t) in enumerate(cases):
        d=make(p,q,k,t,fullcheck=i<9)
        print(d,flush=True)
        for key in ('raw_congruence_checks','sparse_incidence_checks','unit_pivots','modular_rank_checks','direct_smith','nonzeros'):
            totals[key]+=d[key]
    print('ALL PASS', dict(totals))
