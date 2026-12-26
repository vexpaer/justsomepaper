from collections import Counter,defaultdict
from math import prod
from random import Random
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
import sys
sys.set_int_max_str_digits(0)
def dyadic_partition(b,K):
    a=[K]*(b//K);r=b%K
    a += [1<<j for j in range(K.bit_length()-2,0,-1) if r&(1<<j)]
    return a
def had(a,b):return (-1)**((a&b).bit_count())
def gap(h,s):return 0 if h<=s else (h-1)//(s-1)
def allocate(sizes,t,K,s,Ns):
    labs=[(g,j,a) for g,k in enumerate(sizes) for j in range(t) for a in range(k)]
    rad=[sizes[g] for g,j,a in labs];T=prod(rad)
    assert prod(Ns)*(2*K)**len(Ns)*K**(t*K*gap(len(Ns),s))<T
    used=[0]*len(sizes);seg=[];owner=[None]*len(labs);digits=[0]*len(labs);pos=0;skips=0
    for u,N in enumerate(Ns):
        while pos<len(labs) and used[labs[pos][0]]==s:
            g=labs[pos][0];skips+=1
            while pos<len(labs) and labs[pos][0]==g:pos+=1
        start=pos;cap=1;groups=[]
        while cap<=2*N:
            assert pos<len(labs)
            g=labs[pos][0]
            if not groups or groups[-1]!=g:
                groups.append(g);used[g]+=1;assert used[g]<=s
            cap*=rad[pos];owner[pos]=u;pos+=1
        seg.append((start,pos,groups))
        ranges=[(0,0)]
        for i in range(start,pos):
            g,j,a=labs[i];k=rad[i];plus=sum(had(c,a)>0 for c in range(k));minus=k-plus
            lo,hi=ranges[-1];ranges.append((k*lo-minus,k*hi+plus))
        v=N
        for i in range(pos-1,start-1,-1):
            g,j,a=labs[i];k=rad[i];plus=sum(had(c,a)>0 for c in range(k));minus=k-plus;lo,hi=ranges[i-start]
            options=[d for d in range(-minus,plus+1) if (v-d)%k==0 and lo<=(v-d)//k<=hi]
            assert options;digits[i]=options[0];v=(v-digits[i])//k
        assert v==0
    assert skips<=gap(len(Ns),s)
    # Interval coloring with shared reference banks.
    last=[-1]*s;colors=[]
    for a,b,groups in seg:
        color=next(c for c in range(s) if last[c]<groups[0])
        last[color]=groups[-1];colors.append(color)
    return labs,rad,T,seg,owner,digits,colors,skips
def direct(p,q,K,t,s,Ns,brute=False,snf=False):
    P,Q=p*p,q*q;n=P*Q
    assert t+s+1<=P and 2*t*K+2*s<=Q and s>=2 and K>=2
    sizes=dyadic_partition(P//2,K)
    labs,radices,T,segments,owner,digits,colors,skips=allocate(sizes,t,K,s,Ns)
    m=len(labs);rank=len(Ns);b=sum(sizes)
    idx={z:i for i,z in enumerate(labs)}
    offset=0;blocks={}
    for g,k in enumerate(sizes):
        for a in range(k):
            for pool in range(2):blocks[g,a,pool]=offset+pool*k+a
        offset+=2*k
    left={}
    for i,(g,j,a) in enumerate(labs):
        left[i]=(blocks[g,a,0],j+1);left[m+i]=(blocks[g,a,1],j+1)
    ref={};refowner={};chains=[];r=2*m
    for u,(_,_,groups) in enumerate(segments):
        seq=[]
        for g in groups:
            for a in range(sizes[g]):
                ref[u,g,a]=r;refowner[r]=u;left[r]=(blocks[g,a,1],t+1+colors[u]);seq.append(r);r+=1
        chains.append(seq)
    assert len(set(left.values()))==len(left)
    ends={end for start,end,groups in segments}
    eq=defaultdict(list);first=[];second=[];eqrows=[]
    for i,(g,j,a) in enumerate(labs):
        k=sizes[g];pos=j*k+a
        row={idx[g,j,c]:had(a,c) for c in range(k)};row[m+i]=-1
        eq[pos].append(row);first.append(row)
        if owner[i] is None:
            row={i:1}
        else:
            row={m+idx[g,j,c]:had(c,a) for c in range(k)}
            if i+1 not in ends:row[i+1]=-1
            sign=1 if digits[i]>=0 else -1
            selected=[c for c in range(k) if had(c,a)==sign][:abs(digits[i])]
            assert len(selected)==abs(digits[i])
            for c in selected:row[ref[owner[i],g,c]]=-sign
        slot=2*t*K-1 if pos==t*k-1 else t*K+pos
        eq[slot].append(row);second.append(row)
    for u,(start,end,groups) in enumerate(segments):
        seq=chains[u]
        for j in range(len(seq)-1):
            row={seq[j]:1,seq[j+1]:-1};eq[2*t*K+2*colors[u]+j%2].append(row);eqrows.append(row)
        init={start:1};eq[2*t*K+2*colors[u]].append(init);eqrows.append(init)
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
    if snf:
        mat=sp.zeros(r,r)
        for i,rr in enumerate(residual):
            for j,a in rr.items():mat[i,j]=a
        D=smith_normal_form(mat,domain=ZZ);S=smith_normal_form(sp.diag(*Ns),domain=ZZ)
        assert [abs(D[i,i]) for i in range(r)]==[1]*(r-rank)+[abs(S[i,i]) for i in range(rank)]
    lookup=defaultdict(list)
    for row in residual:lookup[canonical(row)].append(row)
    def recover(row):
        got=lookup[canonical(row)].pop()
        if got[min(row)]!=row[min(row)]:got={v:-a for v,a in got.items()}
        assert got==row
        return got
    H=[recover(row) for row in first];Z=[recover(row) for row in second]
    equality=[recover(row) for row in eqrows];assert not any(lookup.values())
    w=0;offset=0
    for u,(a,b,groups) in enumerate(segments):
        seq=chains[u];h=len(seq)
        assert equality[offset:offset+h-1]==[{seq[j]:1,seq[j+1]:-1} for j in range(h-1)]
        assert equality[offset+h-1]=={a:1};offset+=h
    for i,row in enumerate(Z):
        row=dict(row)
        for v,a in list(row.items()):
            if m<=v<2*m:
                for u,x in H[v-m].items():
                    row[u]=row.get(u,0)+a*x
                    if not row[u]:del row[u]
        if owner[i] is None:
            assert row=={i:1};continue
        assert all(refowner[v]==owner[i] for v in row if v>=2*m)
        dig=-sum(a for v,a in row.items() if v>=2*m)
        rr={v:a for v,a in row.items() if v<2*m}
        assert rr==({i:radices[i],i+1:-1} if i+1 not in ends else {i:radices[i]})
        assert dig==digits[i];w=w*radices[i]+dig
        if i+1 in ends:assert w==Ns[owner[i]];w=0
    return dict(p=p,q=q,K=K,t=t,s=s,groups=sizes,rank=rank,order_bits=prod(Ns).bit_length(),capacity_bits=T.bit_length()-1,skips=skips,right_blocks=len(eq),non_singletons=counter,raw_checks=rawchecks,incidence_checks=rc,unit_pivots=unitchecks+r-rank,direct_smith=snf)
if __name__=='__main__':
    rng=Random(1226);stats=Counter();count=0
    cases=[(3,5,2,4,2,1),(3,7,2,5,3,2),(5,7,2,5,3,4),(5,11,4,10,5,6),(5,23,8,20,4,4),(7,19,2,30,18,60),(7,31,4,30,12,20)]
    for p,q,K,t,s,h in cases:
        sizes=dyadic_partition(p*p//2,K);T=prod(k**(k*t) for k in sizes);budget=(T//((2*K)**h*K**(t*K*gap(h,s)))).bit_length()-1
        if budget<h+2:continue
        for Ns in ([2]*h,[rng.randrange(2,2**min(20,max(2,budget//h-1))) for _ in range(h)],[2**max(1,budget//h-1)]*h):
            if not prod(Ns)*(2*K)**h*K**(t*K*gap(h,s))<T:continue
            D=direct(p,q,K,t,s,Ns,brute=t*sum(sizes)<=35,snf=2*t*sum(sizes)+h*sum(sizes)<=120);print(D,flush=True);count+=1
            for k in ('raw_checks','incidence_checks','unit_pivots','direct_smith'):stats[k]+=D[k]
    D=direct(5,23,8,20,4,[2**155-1]*4);print(D,flush=True);count+=1
    for k in ('raw_checks','incidence_checks','unit_pivots','direct_smith'):stats[k]+=D[k]
    # Large-rank theorem example: allocate all small-rank and near-capacity factors without forming enormous ambient grid.
    p,q,K,t,s,h=11,37,4,90,30,200
    sizes=dyadic_partition(p*p//2,K);T=prod(k**(k*t) for k in sizes)
    cap=T//((2*K)**h*K**(t*K*gap(h,s)))
    for Ns in ([2]*h,[2**29-1]*h,[2**5500]+[2]*(h-1)):
        labs,rs,T,segs,owner,digits,colors,skips=allocate(sizes,t,K,s,Ns)
        assert len(segs)==h and max(colors)<s
        print('LARGE ALLOCATION',h,'budget bits',cap.bit_length()-1,'order bits',prod(Ns).bit_length(),'skips',skips)
    print('ALL PASS',count,'actual CRT selections',dict(stats))
