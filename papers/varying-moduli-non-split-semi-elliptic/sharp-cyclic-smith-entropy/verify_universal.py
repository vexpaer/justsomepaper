from collections import Counter,defaultdict
from math import prod
from random import Random
from itertools import product
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
import sys
sys.set_int_max_str_digits(0)
def dyadic_partition(b,K):
    if b<K: raise ValueError
    sizes=[K]*(b//K)
    r=b%K
    for j in range(K.bit_length()-2,-1,-1):
        if r&(1<<j):sizes.append(1<<j)
    assert sum(sizes)==b
    return sizes
def had(a,b):return (-1)**((a&b).bit_count())

def direct(p,q,K,t,N,brute=False,snf=False):
    P,Q=p*p,q*q;n=P*Q
    sizes=dyadic_partition(P//2,K);b=sum(sizes);m=b*t;r=2*m+2*b
    assert 2*t*K+5<=Q and t<=P-3 and K>=2
    labs=[(g,j,a) for g,k in enumerate(sizes) for j in range(t) for a in range(k)]
    C=[(g,a) for g,k in enumerate(sizes) for a in range(k)]
    idx={x:i for i,x in enumerate(labs)}
    cidx={x:2*m+i for i,x in enumerate(C)}
    negidx={x:2*m+b+i for i,x in enumerate(C)}
    # map a variable to its depth-one block and nonanchor leaf
    offset=0;blocks={}
    for g,k in enumerate(sizes):
        for a in range(k):
            for pool in range(2):blocks[g,a,pool]=offset+pool*k+a
        offset+=2*k
    left={}
    for i,(g,j,a) in enumerate(labs):
        left[i]=(blocks[g,a,0],j+1);left[m+i]=(blocks[g,a,1],j+1)
    for i,(g,a) in enumerate(C):
        left[2*m+i]=(blocks[g,a,1],t+1);left[2*m+b+i]=(blocks[g,a,1],t+2)
    radices=[sizes[g] for g,j,a in labs]
    T=prod(radices);assert 1<=N<T
    digits=[];val=N
    for k in radices[::-1]:
        val,d=divmod(val,k);digits.append(d)
    digits=digits[::-1];assert val==0
    # independent exact reconstitution from mixed-radix place values
    assert N==sum(digits[i]*prod(radices[i+1:]) for i in range(m)) if m<=100 else True
    eq=defaultdict(list);first=[];second=[];eqrows=[]
    for i,(g,j,a) in enumerate(labs):
        k=sizes[g];pos=j*k+a
        row={idx[g,j,c]:had(a,c) for c in range(k)}
        row[m+i]=-1
        eq[pos].append(row);first.append(row)
        row={m+idx[g,j,c]:had(c,a) for c in range(k)}
        if i+1<m:row[i+1]=-1
        for c in range(digits[i]):
            e=had(c,a)
            row[(negidx if e==1 else cidx)[g,c]]=-e
        slot=2*t*K-1 if pos==t*k-1 else t*K+pos
        eq[slot].append(row);second.append(row)
    for i in range(b-1):
        v=2*m+i;row={v:1,v+1:-1}
        eq[2*t*K+i%2].append(row);eqrows.append(row)
    for i in range(b):
        v=2*m+b+i;u=2*m+(i+1)%b
        row={v:1,u:1}
        color=2 if b%2 and i==b-1 else i%2
        eq[2*t*K+2+color].append(row);eqrows.append(row)
    init={0:1};eq[2*t*K].append(init);eqrows.append(init)
    assert sum(map(len,eq.values()))==r
    coords=lambda d,l,z:(d%z+z*(l%z),d//z+z*(l//z))
    crt=lambda a,b:(a+P*((b-a)*pow(P,-1,Q)%Q))%n
    def pt(d,l,F,y):
        a=coords(d,l,p);b=coords(F,y,q)
        return tuple(crt(i,j) for i,j in zip(a,b))
    # Each selected incidence column is represented by actual slope and modular residue.
    colmap={(Q,*coords(d,l,p)):i for i,(d,l) in left.items()}
    counter=r;allpoints=set();rawchecks=0;unitchecks=0;rc=0
    residual=[]
    for F,batch in sorted(eq.items()):
        assert F<Q
        used=set();cursor=0;retained=[];local=[]
        for row in batch:
            groups=defaultdict(dict)
            for v,a in row.items():
                d,l=left[v];assert a in (-1,1) and a not in groups[d]
                groups[d][a]=l
            ds=sorted(groups);h=len(ds)
            assert h>=1 and not used.intersection(ds)
            used.update(ds)
            ys=list(range(cursor,cursor+h));cursor+=h;assert cursor<=P
            # Distinct selected box cosets and right-strip cosets.
            for j in range(1,h):
                key=(P,*coords(F,ys[j],q));assert key not in colmap
                colmap[key]=counter;local.append(counter);counter+=1
            for j,d in enumerate(ds):
                l1=groups[d].get(1,0);l2=groups[d].get(-1,0);assert l1!=l2
                z=pt(d,l1,F,ys[j])
                key=(p*q,z[0]%(p*q),z[1]%(p*q));assert key not in colmap
                colmap[key]=counter;local.append(counter);counter+=1
                retained.extend([pt(d,l1,F,ys[j]),pt(d,l2,F,ys[(j+1)%h])])
        assert len(set(retained))==len(retained) and not set(retained)&allpoints
        allpoints.update(retained)
        local_set=set(local)
        cand=[(k,v) for k,v in colmap.items() if v<r or v in local_set] if brute else []
        M=[]
        for a,b0 in retained:
            rr={colmap[k]:1 for s in (Q,P,p*q) if (k:=(s,a%(n//s),b0%(n//s))) in colmap}
            if brute:
                test={v:1 for (s,u,v0),v in cand if (a-u)%(n//s)==0 and (b0-v0)%(n//s)==0}
                rawchecks+=len(cand)
                assert rr==test
            M.append(rr);rc+=3
        for l in local:
            j=next((j for j,row in enumerate(M) if abs(row.get(l,0))==1),None)
            assert j is not None
            pivot=M.pop(j);sgn=pivot[l]
            for row in M:
                a=row.get(l,0)
                if a:
                    for v,b0 in pivot.items():
                        row[v]=row.get(v,0)-a*sgn*b0
                        if not row[v]:del row[v]
            unitchecks+=1
        canonical=lambda row:tuple((v,row[v]*row[min(row)]) for v in sorted(row))
        assert Counter(map(canonical,M))==Counter(map(canonical,batch))
        residual+=M
    assert len(allpoints)==counter and len(residual)==r
    # Direct Smith of the raw reduced presentation for small instances.
    if snf:
        mat=sp.zeros(r,r)
        for i,rr in enumerate(residual):
            for j,a in rr.items():mat[i,j]=a
        D=smith_normal_form(mat,domain=ZZ)
        assert [abs(D[i,i]) for i in range(r)]==[1]*(r-1)+[N]
    # Actual residues reconstructed above; orient by matching the target rows.
    lookup=defaultdict(list)
    for row in residual:
        lookup[canonical(row)].append(row)
    def recover(row):
        got=lookup[canonical(row)].pop()
        if got[min(row)]!=row[min(row)]:got={v:-a for v,a in got.items()}
        assert got==row
        return got
    H=[recover(row) for row in first];Z=[recover(row) for row in second]
    equality=[recover(row) for row in eqrows]
    assert not any(lookup.values())
    # Exact U substitution gives diagonal mixed-radix recurrence.
    # Collapse C variables via actual equality rows (all are adjacent equalities).
    assert all(row=={2*m+i:1,2*m+i+1:-1} for i,row in enumerate(equality[:b-1]))
    assert all(row=={2*m+b+i:1,2*m+(i+1)%b:1} for i,row in enumerate(equality[b-1:-1]))
    assert equality[-1]=={0:1}
    w=0
    for i,row in enumerate(Z):
        row=dict(row)
        for v,a in list(row.items()):
            if m<=v<2*m:
                for u,x in H[v-m].items():
                    row[u]=row.get(u,0)+a*x
                    if not row[u]:del row[u]
        dig=sum(a if v<2*m+b else -a for v,a in row.items() if v>=2*m)
        rr={v:a for v,a in row.items() if v<2*m}
        assert rr==({i:radices[i],i+1:-1} if i+1<m else {i:radices[i]})
        assert dig==digits[i];w=w*radices[i]+dig
    assert w==N
    return dict(p=p,q=q,K=K,t=t,group_sizes=sizes,Nbits=N.bit_length(),capacity_bits=T.bit_length()-1,right_blocks=len(eq),non_singletons=counter,raw_checks=rawchecks,incidence_checks=rc,unit_pivots=unitchecks+2*m+2*b-1,direct_smith=snf)

if __name__=='__main__':
    rng=Random(33809);stats=Counter();mats=0
    cases=[(2,3,2,1),(3,5,2,1),(3,5,2,2),(3,5,2,5),(3,7,4,5),(3,7,2,6),(5,7,2,8),(5,11,4,14),(5,23,8,22),(7,31,8,46),(11,83,16,118)]
    for p,q,K,t in cases:
        sizes=dyadic_partition(p*p//2,K)
        T=prod(k**(k*t) for k in sizes)
        # exhaustive mini case, boundary 1 and T-1, deterministic random controls
        Ns=range(1,T) if T<=32 else [1,T-1,rng.randrange(1,T),rng.randrange(1,T)]
        for N in Ns:
            m=t*sum(sizes);r=2*m+2*sum(sizes)
            D=direct(p,q,K,t,N,brute=r<=80,snf=r<=110)
            print(D,flush=True);mats+=1
            for key in ('raw_checks','incidence_checks','unit_pivots','direct_smith'):stats[key]+=D[key]
    print('ALL PASS',mats,'actual CRT selections',dict(stats))
