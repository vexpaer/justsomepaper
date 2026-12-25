import random
from collections import defaultdict
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def construct(ks,p,q):
    P,Q=p*p,q*q
    cap=min(P-1,Q//3)
    ns=[[],[]]; strips=[]; occurrences=[]; adds=[]; terminal=[]
    def alloc(side,count,t):
        arr=ns[side]
        if not arr or arr[-1]+count>cap: arr.append(0)
        block=len(arr)-1; result=[]
        for _ in range(count):
            arr[-1]+=1
            v=(side,block,arr[-1],t)
            strips.append(v); result.append(v)
        return result
    for t,k in enumerate(ks):
        ops=[]; j=0
        for bit in bin(k)[3:]:
            ops.append((j,j,j+1)); j+=1
            if bit=='1': ops.append((j,0,j+1)); j+=1
        groups=[[] for _ in range(j+1)]
        for a,b,c in ops:
            x,y,z=alloc(0,3,t)
            for i,v in zip((a,b,c),(x,y,z)): groups[i].append(v)
            adds.append((x,y,z))
        v=alloc(0,1,t)[0]; groups[-1].append(v);terminal.append(v)
        occurrences.extend(groups)
    anchor=lambda v:(v[0],v[1],0,v[3])
    relations=[]
    for x,y,z in adds:
        u=alloc(1,1,x[3])[0]
        relations.extend([(anchor(y),y,u),(x,z,u)])
    for group in occurrences:
        for x,y in zip(group,group[1:]):
            u=alloc(1,1,x[3])[0]
            relations.extend([(anchor(x),x,u),(anchor(y),y,u)])
    assert sum(map(len,ns))<=P
    # Independent randomized greedy coloring, not the alternating-path replay.
    edges=[(r,(0,r[0][1]),(1,r[2][1])) for r in relations]+[((v,), (0,v[1]),(2,i)) for i,v in enumerate(terminal)]
    rng=random.Random(1618)
    colors=None
    for _ in range(40):
        used=defaultdict(set); temp={}
        order=list(range(len(edges))); rng.shuffle(order)
        for i in order:
            r,a,b=edges[i]
            c=next((c for c in range(Q) if c not in used[a] and c not in used[b]),None)
            if c is None: break
            used[a].add(c);used[b].add(c);temp[i]=c
        if len(temp)==len(edges): colors=temp;break
    assert colors is not None
    def A(v):
        side,b,l,t=v
        b+=len(ns[0]) if side else 0
        return (b%p+p*(l%p),b//p+p*(l//p))
    def B(b,l): return (b%q+q*(l%q),b//q+q*(l//q))
    def pt(a,b):
        return tuple(x+P*((y-x)*pow(P,-1,Q)%Q) for x,y in zip(a,b))
    col=[];row=[]; counts=defaultdict(int)
    for v in strips: col.append((Q,pt(A(v),(0,0)),v[3]))
    for i,(r,_,_) in enumerate(edges):
        c=colors[i]; y0=B(c,0)
        if len(r)==1:
            v=r[0]; a=A(v); a0=A(anchor(v));t=v[3]
            col.append((p*q,pt(a,y0),t));row.extend([(pt(a,y0),t),(pt(a0,y0),t)])
        else:
            x,z,u=r; a,b,uu=A(x),A(z),A(u);u0=A(anchor(u));t=z[3]
            counts[c]+=1;assert counts[c]<Q
            y1=B(c,counts[c])
            col.extend([(P,pt((0,0),y1),t),(p*q,pt(a,y0),t),(p*q,pt(uu,y0),t)])
            row.extend([(pt(a,y1),t),(pt(b,y0),t),(pt(u0,y1),t),(pt(uu,y0),t)])
    n=P*Q
    assert len(row)==len(col)==24*len(occurrences)-22*len(ks)
    assert len({a for a,_ in row})==len(row)
    assert len({(m,tuple(z%(n//m) for z in a)) for m,a,_ in col})==len(col)
    M=[]
    for a,t in row:
        d={}
        for j,(m,b,u) in enumerate(col):
            if all((x-y)%(n//m)==0 for x,y in zip(a,b)):
                assert t==u;d[j]=1
        M.append(d)
    return M

def verify(ks,p,q):
    M=construct(ks,p,q);h=len(M)
    if h<300:
        D=smith_normal_form(Matrix([[r.get(j,0) for j in range(h)] for r in M]),domain=ZZ)
        # Compare to Smith of direct-sum presentation; may combine factors.
        E=smith_normal_form(Matrix.diag(*ks),domain=ZZ)
        a=[abs(D[i,i]) for i in range(h) if abs(D[i,i])!=1]
        b=[abs(E[i,i]) for i in range(len(ks)) if abs(E[i,i])!=1]
        assert a==b
    # Independent sparse row elimination (last row first, reversed pivot).
    while True:
        pick=next(((i,j,c) for i in reversed(range(len(M))) for j,c in reversed(list(M[i].items())) if c in (-1,1)),None)
        if pick is None: break
        i,j,c=pick;R=M.pop(i)
        for r in M:
            x=r.get(j,0)
            if not x: continue
            for l,z in R.items():
                v=r.get(l,0)-x*c*z
                if v:r[l]=v
                elif l in r:del r[l]
    assert all(len(r)==1 for r in M)
    assert sorted(abs(next(iter(r.values()))) for r in M)==sorted(ks)
    return h*h

if __name__=='__main__':
    cases=[([k],5,7) for k in range(2,16)]+[([2,3],5,7),([4,8,12],5,7),([7,11,13],5,7),([123456789],5,7)]
    print('PASS',len(cases),'independent matrices',sum(verify(*x) for x in cases),'entries')
