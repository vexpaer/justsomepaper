"""Exact replay of one arbitrary larger dimension and four equal dimensions.
The degree-bounded polynomial tests are re-evaluated on the 144 orbits,
then a rational Neumann bound certifies all parameters up to the radius."""
from itertools import product
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
from math import prod,comb
import json,gzip,sys,os
from collections import defaultdict
import numpy as np
from sympy import Matrix
from flint import fmpq_mat,fmpq,fmpz_mat
max_orbit=None
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"mixed-three"))
from verify_mixed5_fixed import (S,labels,reps,ix,canon,compose,ia,ib,ic,
                                O,m,routes,hist, P,cyc,inv,mul,local)

if not __debug__:raise RuntimeError("Use assertion checking.")
def coeff(v,y):
    a=0
    for x in v[::-1]:a=a*y+x
    return a
def row_comm(h):
    v=[0]*m
    for g in range(6):
        v[ix[canon(tuple(int(compose[g,p])for p in h))]]+=1
        v[ix[canon(tuple(int(compose[p,g])for p in h))]]-=1
    return v
max_orbit=int(np.max(np.bincount(O)))
R,piv=Matrix([row_comm(w)for w in reps]).rref()
R=R[:len(piv),:]
free=[i for i in range(m)if i not in piv]
assert all(v.q==1 for v in R)
Rp=np.array(R[:,free].tolist(),dtype=object)
def quotient(v):
    r=np.asarray(v,dtype=object)
    return (r[free]-r[list(piv)]@Rp).tolist()

def w_weights(y):
    W={}
    def v(p):
        k=cyc(p)
        return 4+4*y-y*y if k==3 else (-2*y-y*y if k==2 else 2*y*y)
    vec=[0]*m;vec0=[0]*m
    for singleton in range(5):
        rem=[i for i in range(5)if i!=singleton]
        for j in rem[1:]:
            pair=((rem[0],j),tuple(i for i in rem[1:]if i!=j))
            for k,rr in enumerate(reps):
                r=[P[i]for i in rr]
                c=int(rr[0] in (0,ib)) if singleton==0 else v(r[singleton])+v(mul(inv(r[singleton]),P[ib]))
                for a,b in pair:
                    c*=int(r[a]==r[b])if a==0 else v(mul(inv(r[a]),r[b]))
                if singleton:vec[k]+=c
                else:vec0[k]+=c
    return vec0,vec
@lru_cache(None)
def positive_block(y,key,sites):
    k='A' if key=='LA'else key
    V=np.ones((len(S),1,1),np.int64)
    bound=1
    for i,t in enumerate(sites):
        A=np.array([local(y if i else 0,k,t,p)for p in P],dtype=np.int64)
        bound*=int(np.max(np.abs(A)))
        assert 40*len(S)*bound < 2**62
        A=A[labels[:,i]]
        f,g=V.shape[1],A.shape[1]
        V=np.einsum('pij,pkl->pikjl',V,A).reshape(len(S),f*g,f*g)
    V=V+V.transpose(0,2,1)
    Y=np.zeros((m,V.shape[1],V.shape[1]),np.int64)
    if key=='LA':
        np.add.at(Y,O,-2*V)
        for s in routes:np.add.at(Y,s,3*V)
    else:np.add.at(Y,O,V)
    return Y
def C_of(y):
    return (np.array([1,0,0,0,0,0],np.int64),
            np.array([(y+2)**cyc(p)*y**(3-cyc(p))for p in P],np.int64))
def Newton(y,sites):
    assert len(set(sites))==len(sites)and all(i in (0,2,3,4)for i in sites)
    C0,C=C_of(y);out=np.zeros(m,np.int64)
    wav=(2+2*y)*C[compose[:,ib]]-y*C-(2+y)*C[compose[:,ic]]
    factors=[(abs(int(np.sum(C0 if i==0 else C))) if i in sites else int(np.max(abs(C0 if i==0 else C)))) for i in (0,2,3,4)]
    assert 6*max_orbit*int(np.max(abs(wav)))*prod(factors) < 2**62
    for j in range(6):
        p=compose[labels,j]
        z=p[:,1]
        v=wav[z]
        for i in (0,2,3,4):
            T=C if i else C0
            v*=sum(T)if i in sites else T[p[:,i]]
        out+=hist(v)
    return out.tolist()
def obj_eq(y):
    C0,C=C_of(y)
    q=(C-C[compose[ia]])
    assert max_orbit*(16*int(np.max(abs(C)))**4+(y+2)**2*int(np.max(abs(q)))**4)<2**62
    norm=np.ones(len(S),np.int64);flips=norm.copy();G=norm.copy()
    for i in range(5):
        f=C if i else C0;q=labels[:,i]
        norm*=f[q];G*=f[compose[ia,q]];flips*=f[q]-f[compose[ia,q]]
    return (16*hist(norm)-(y+2)**2*hist(flips)).tolist(),hist(G).tolist()

def validate(fn):
    blob=Path(fn).read_bytes()
    data=json.loads(gzip.decompress(blob) if str(fn).endswith('.gz') else blob)
    keep=data['keep']; assert sorted(set(keep))==keep and len(keep)==len(free)-2
    missing=[i for i in range(len(free))if i not in keep]
    U,V=w_weights(F(1,2));i,j=(free[k]for k in missing)
    assert U[i]*V[j]!=U[j]*V[i]
    cs=data['columns'];assert len(cs)>=len(keep) and sum(t['type']=='eq'for t in cs)==1
    assert all(col['div_const']>0 and all(type(x) is int and x>=0 for x in col['div_roots']) for col in cs if col['type']!='eq')
    degree=max([18,len(data['objective'])-1]+[
        max(len(col['quotient_poly'])-1+len(col['div_roots']),
            12+2*max(len(p)-1 for p in col['vector']))
        for col in cs if col['type']!='eq'])
    # At least degree+1 nodes; conservative extra four degrees already
    # included in 12 (PPT probe <=8, benchmark numerator <=4).
    # Newton probes have degree <=13, plus benchmark degree <=4.
    degree=max(degree,len(next(col['quotient_poly']for col in cs if col['type']=='eq'))-1)
    groups=defaultdict(list)
    for j,col in enumerate(cs):
        groups[(col["type"],tuple(col.get("sites",())))].append(j)
    nodes=[0]+[s*r for r in range(1,(degree+2)//2+1)for s in (-1,1)]
    shards=int(os.environ.get('WH_SHARDS','1'))
    shard=int(os.environ.get('WH_SHARD','0'))
    assert shards>=1 and 0<=shard<shards
    if os.environ.get('WH_VERIFY','all')=='coverage':nodes=[]
    for yn,y in enumerate(nodes):
        if yn%shards!=shard:continue
        ob,eq=obj_eq(y);W=w_weights(y)
        assert all(sum(a*b for a,b in zip(z,w))==0 for w in W for z in (ob,eq))
        assert [coeff(v,y)for v in zip(*data['objective'])]==[quotient(ob)[j]for j in keep]
        for (kind,sites), ids in groups.items():
            if kind=='eq':
                assert len(ids)==1
                raws=[eq]
            elif kind=='newton':
                base=Newton(y,sites)
                raws=[]
                for j in ids:
                    v=cs[j]['vector'];assert len(v)==1
                    r=coeff(v[0],y)
                    raws.append([r*r*q for q in base])
            else:
                assert kind in ('reg','A','B','LA')
                assert len(sites)==5 and all(k in (0,1,2)for k in sites)
                A=positive_block(y,kind,sites)
                n=A.shape[-1]
                # Use the triangular coordinates of the symmetric
                # physical compression. Contract exactly in FLINT.
                ij=[(i,j)for i in range(n)for j in range(i,n)]
                M=fmpz_mat([[int(v[i,j])for i,j in ij]for v in A])
                x=[]
                for u in ids:
                    v=[coeff(q,y)for q in cs[u]['vector']]
                    assert len(v)==n
                    x.append([(1 if i==j else 2)*v[i]*v[j]for i,j in ij])
                Z=fmpz_mat(x)*M.transpose()
                raws=[list(map(int,r))for r in Z.tolist()]
            for j,raw in zip(ids,raws,strict=True):
                col=cs[j]
                dv=1 if kind=='eq'else col['div_const']*prod(y+c for c in col['div_roots'])
                assert all(sum(a*b for a,b in zip(raw,w))==0 for w in W)
                V0=quotient(raw)
                assert [dv*coeff(v,y)for v in zip(*col['quotient_poly'])]==[V0[j]for j in keep],(y,kind)
        positive_block.cache_clear()
        if os.environ.get('WH_PROGRESS'):
            print('Exact orbit polynomials agree at y='+str(y),flush=True)
    if os.environ.get('WH_VERIFY','all')=='polynomial':
        print(f'Polynomial replay passed for shard {shard+1}/{shards}.',flush=True)
        return
    l=len(keep)
    D=max(len(data['objective']),*(len(t['quotient_poly'])for t in cs))
    polys=[t['quotient_poly']for t in cs]+[data['objective']]
    C=[[[o[k][j]if k<len(o)else 0 for o in polys]for j in range(l)]for k in range(D)]
    if 'charts' in data:
        intervals=verify_charts(C,cs,data['charts'])
        if 'finite_runs' in data:verify_finite(C,cs,data,intervals)
        return
    assert len(cs)==l
    M=fmpq_mat([r[:-1]for r in C[0]])
    Z=fmpq_mat([[q for r in C for q in r[i]]for i in range(l)])
    Y=M.solve(Z)
    anchor=[Y[i,l]for i in range(l)]
    assert all(v>0 for v,o in zip(anchor,cs)if o['type']!='eq')
    scale=[abs(v)if v else fmpq(1)for v in anchor]
    x=fmpq(data['radius']);assert 0<x<=1
    delt=fmpq(0);err=fmpq(0)
    for k in range(1,D):
        a=k*(l+1)
        delt+=x**k*max(sum(abs(Y[i,a+j]*scale[j]/scale[i])for j in range(l))for i in range(l))
        err+=x**k*max(abs((Y[i,a+l]-sum(Y[i,a+j]*anchor[j]for j in range(l)))/scale[i])for i in range(l))
    assert delt<=fmpq(1,2)and err<=fmpq(1,4)
    print('Independent exact polynomial-tail verification passed for y in (0,',x,']; dimensions b>=',2/x+1)
def verify_charts(C, cs, charts):
    intervals=[]
    D,m,n=len(C),len(C[0]),len(cs)
    eq=next(i for i,p in enumerate(cs)if p['type']=='eq')
    for ch in charts:
        l,h=map(fmpq,(ch['lo'],ch['hi']));assert 0<=l<h<=1
        B=ch['reserve'];assert len(B)==m and len(set(B))==m and eq in B
        W=[{int(j):fmpq(t)for j,t in ch[name].items()}for name in ('seed0','seed1')]
        for w in W:
            assert all(0<=j<n and (t>=0 or j==eq)for j,t in w.items())
            assert all(j in w and (w[j]>0 or j==eq)for j in B)
        center=(l+h)/2
        basis=[[sum(C[k][i][j]*center**k for k in range(D))for j in B]for i in range(m)]
        M=fmpq_mat(basis)
        R=M.solve(fmpq_mat([[C[k][i][j]for k in range(D)for j in B]for i in range(m)]))
        step=h-l
        controls=[]
        for row in range(D+1):
            controls.append([sum(fmpq(comb(k,e)*comb(row,e),comb(D,e))*l**(k-e)*step**e
                                 for e in range(min(k,row)+1))for k in range(D+1)])
        scale=[min(w[j]for w in W)if j!=eq else max([fmpq(1),*(abs(w[j])for w in W)])for j in B]
        all_entries=fmpq_mat([
            [R[i,m*k+j]-(int(i==j) if k==0 else 0)for k in range(D)]+[0]
            for i in range(m)for j in range(m)])
        preconditioned=all_entries*fmpq_mat(controls).transpose()
        H=[[max(abs(preconditioned[m*i+j,k])for k in range(D+1))*scale[j]/scale[i]
            for j in range(m)]for i in range(m)]
        keys=set(W[0])|set(W[1])
        p1={j:(W[1].get(j,0)-W[0].get(j,0))/step for j in keys}
        p0={j:W[0].get(j,0)-l*p1[j]for j in keys}
        Q=[[ (C[k][i][-1]-sum(C[k][i][j]*p0[j]for j in keys) if k<D else fmpq(0))-
             (sum(C[k-1][i][j]*p1[j]for j in keys) if k else 0)
             for k in range(D+1)]for i in range(m)]
        for u in (l,h):
            assert all(sum(v*u**k for k,v in enumerate(row))==0 for row in Q)
        PP=M.solve(fmpq_mat(Q))*fmpq_mat(controls).transpose()
        maxima=[max(abs(PP[i,j]/scale[i])for j in range(D+1))for i in range(m)]
        # Fast exact scalar norm check; the entrywise check is only
        # needed if the stronger bound captures an otherwise lost chart.
        if 'correction_box' in ch:
            zz=list(map(fmpq,ch['correction_box']))
            assert len(zz)==m and all(0<v<1 for v in zz)
            assert all(maxima[i]+sum(t*v for t,v in zip(H[i],zz))<zz[i]for i in range(m))
        elif max(map(sum,H))+max(maxima)>=1:
            Z=fmpq_mat([[int(i==j)-H[i][j]for j in range(m)]for i in range(m)])
            proof=Z.solve(fmpq_mat([[1,v]for v in maxima]))
            assert all(proof[i,0]>0 and 0<=proof[i,1]<1 for i in range(m))
        intervals.append((l,h))
        print('Independent exact interval chart verified',l,h,flush=True)
    return intervals
def verify_finite(C,cs,data,intervals):
    fixed=data['fixed_replays'];assert fixed==[3,4,5,8,12,25]
    assert any(l==0 for l,h in intervals)
    tail=max(h for l,h in intervals if l==0)
    cap=-( (-(2/tail).numerator)//(2/tail).denominator )
    D,m,n=len(C),len(C[0]),len(cs)
    eq=next(j for j,v in enumerate(cs)if v['type']=='eq')
    table=np.array(C,dtype=np.int64)
    covered=set(fixed)
    batches=int(os.environ.get('WH_DIM_SHARDS','1'))
    batch=int(os.environ.get('WH_DIM_SHARD','0'))
    assert batches>=1 and 0<=batch<batches
    for lo,hi,J in data['finite_runs']:
        assert type(lo) is int and type(hi) is int and 3<=lo<=hi<=cap
        assert len(J)==len(set(J))==m and eq in J and all(type(j) is int and 0<=j<n for j in J)
        pol=table[:,:,J+[n]].astype(object).reshape(D,-1)
        for b in range(lo,hi+1):
            assert b not in covered
            covered.add(b)
            if b%batches!=batch:continue
            # At y=2/(b-1) use a common positive denominator and
            # evaluate the matrix exactly as an integer polynomial.
            weights=np.array([2**k*(b-1)**(D-1-k)for k in range(D)],dtype=object)
            P=(weights@pol).reshape(m,m+1)
            L=fmpq_mat([[int(z)for z in row[:-1]]for row in P])
            q=fmpq_mat([[int(row[-1])]for row in P])
            u=L.solve(q)
            assert all(u[j,0]>0 for j,k in enumerate(J)if k!=eq),b
            if b%100==0 and os.environ.get('WH_PROGRESS'):print('Exact positivity through check b='+str(b),flush=True)
    assert set(range(3,cap+1))<=covered
    print(f'Exact finite rank/positivity coverage verified through b={cap} (shard {batch+1}/{batches}), with six fixed independent replays; the interval chart covers the rest.',flush=True)
if __name__=='__main__':
    import sys
    for fn in sys.argv[1:] or [str(Path(__file__).with_name('mixed5-all-certificate.json.gz'))]:
        validate(fn)
