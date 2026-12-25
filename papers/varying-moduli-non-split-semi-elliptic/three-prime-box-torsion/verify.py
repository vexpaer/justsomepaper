"""Exact Smith normal forms, CRT support checks and finite box audits."""
from itertools import combinations, permutations, product
from math import prod
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def smith(A, ncol=None):
    if not A or not A[0]:
        return []
    D=smith_normal_form(Matrix(A),domain=ZZ)
    d=[abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i]]
    assert all(b%a==0 for a,b in zip(d,d[1:]))
    return d

def modrank(A,p):
    if not A or not A[0]:return 0
    B=[[v%p for v in r] for r in A]
    k=0
    for j in range(len(B[0])):
        i=next((i for i in range(k,len(B)) if B[i][j]),None)
        if i is None:continue
        B[i],B[k]=B[k],B[i]
        c=pow(B[k][j],-1,p)
        for i in range(k+1,len(B)):
            if B[i][j]:
                m=B[i][j]*c%p
                for l in range(j,len(B[0])):B[i][l]=(B[i][l]-m*B[k][l])%p
        k+=1
        if k==len(B):break
    return k

def barycentric(triangles):
    triangles={tuple(sorted(tri)) for tri in triangles}
    vs=sorted({v for t in triangles for v in t})
    es=sorted({e for t in triangles for e in combinations(t,2)})
    ts=sorted(triangles)
    vi={v:i for i,v in enumerate(vs)}
    ei={e:i for i,e in enumerate(es)}
    ti={t:i for i,t in enumerate(ts)}
    B=sorted({(vi[v],ei[e],ti[t]) for t in ts for e in combinations(t,2) for v in e})
    assert len(B)==6*len(ts)
    return B,(len(vs),len(es),len(ts))

def line_matrix(B):
    E=sorted({(k,tuple(x for i,x in enumerate(b) if i!=k)) for b in B for k in range(3)})
    D=[[int(tuple(x for i,x in enumerate(b) if i!=k)==e)*(-1)**k for k,e in E] for b in B]
    assert all(sum(abs(v) for v in r)==3 for r in D)
    return D,E

def moore(m,offset):
    # Target circle 0,1,2; distinct domain vertices 3,...,3m+2; apex 3m+3.
    v=lambda i:offset+i%3
    u=lambda i:offset+3+i%(3*m)
    w=offset+3*m+3
    T=[]
    for i in range(3*m):
        T.extend([(u(i),v(i),v(i+1)),(u(i),u(i+1),v(i+1)),(w,u(i),u(i+1))])
    assert all(len(set(t))==3 for t in T)
    return T,offset+3*m+4

def wedge(ms):
    T=[];offset=1
    for m in ms:
        t,new=moore(m,offset)
        T.extend(tuple(0 if x==offset else x for x in s) for s in t)
        offset=new
    return T

def crt_pair(b,ps):
    n=prod(ps)
    xs=[]
    for j in (0,1):
        xs.append(sum((a//p if j==0 else a%p)*(n//p)*pow(n//p,-1,p) for a,p in zip(b,ps))%n)
    return tuple(xs)

def coset_audit(B,E,ps):
    n=prod(ps);shape=tuple(p*p for p in ps)
    X=list(product(*(range(k) for k in shape)))
    assert len(X)==n*n
    points={b:crt_pair(b,ps) for b in X}
    assert len(set(points.values()))==n*n
    U=set(B);removed=set(X)-U
    assert all(0<=a<k for b in B for a,k in zip(b,shape))
    checks=0
    for k,e in E:
        p=ps[k]
        def row(a):
            it=iter(e)
            return tuple(a if j==k else next(it) for j in range(3))
        support={points[row(a)] for a in range(p*p)}
        x,y=points[row(0)]
        direct={((x+i*n//p)%n,(y+j*n//p)%n) for i in range(p) for j in range(p)}
        assert support==direct
        for b in B:
            assert (points[b] in direct)==(tuple(a for j,a in enumerate(b) if j!=k)==e)
            checks+=1
    # Lift into actual X=(Z/L)^2: Y=X[nt], each block has t^2 rows;
    # verify pairwise disjointness and subgroup-step consistency for every block.
    t=ps[0];L=n*t*n
    allrows=set(); blocks={}
    for x,y in points.values():
        # Y points are multiples L/(nt)=n. Quotient coordinate is mod n.
        block={((x+i*n)*n%L,(y+j*n)*n%L) for i in range(t) for j in range(t)}
        assert len(block)==t*t and not block.intersection(allrows)
        allrows.update(block);blocks[(x,y)]=block
        assert all((n*t*a)%L==0 for a,_ in block) and all((n*t*a)%L==0 for _,a in block)
    assert len(allrows)==(n*t)**2
    for k,e in E:
        p=ps[k]
        fixed=[tuple(a if j==k else e[j-(j>k)] for j in range(3)) for a in range(p*p)]
        support=set().union(*(blocks[points[b]] for b in fixed))
        x,y=points[fixed[0]]
        step=L//(t*p)
        direct={((n*x+i*step)%L,(n*y+j*step)%L) for i in range(t*p) for j in range(t*p)}
        assert support==direct
        checks+=len(support)
    return len(removed),checks,len(allrows)

def boxes(a,b):
    X=list(product(range(a),range(b)))
    # point, row, column and whole-box columns.
    supports=[{x} for x in X]
    supports += [{x for x in X if x[0]==i} for i in range(a)]
    supports += [{x for x in X if x[1]==j} for j in range(b)]
    supports += [set(X)]
    return X,supports

def two_factor_test():
    r=Random(42025);checks=0
    for a,b in [(2,2),(2,3),(3,3),(3,4),(4,4)]:
        X,C=boxes(a,b)
        masks=range(1<<len(C)) if (a,b)==(2,2) else [r.getrandbits(len(C)) for _ in range(100)]
        for mask in masks:
            A=[[int(x in c) for j,c in enumerate(C) if mask>>j&1] for x in X]
            d=smith(A)
            assert all(v==1 for v in d)
            checks+=1
    return checks

if __name__=='__main__':
    rp=[tuple(map(int,s)) for s in '123 124 135 146 156 236 245 256 345 346'.split()]
    B,shape=barycentric(rp)
    A,E=line_matrix(B)
    d=smith(A)
    assert shape==(6,15,10) and len(B)==60 and len(E)==90 and d==[1]*59+[2]
    for p in (2,3,5,7,11):
        assert modrank(A,p)==60-(p==2)
    u,checks,lift=coset_audit(B,E,[3,5,7])
    assert u==10965 and u+len(E)==11055 and lift==99225
    print(f'RP2: {len(B)} triangles, {len(E)} lines, {u} unit columns; 59 unit and one 2 Smith factors after elimination')
    print(f'whole retained rank over Q/odd fields={u+60}, characteristic 2={u+59}; CRT cross-checks={checks}, lifted rows={lift}')
    for ms in [[2],[3],[4],[5],[6],[2,3],[2,4]]:
        B,shape=barycentric(wedge(ms))
        A,E=line_matrix(B)
        d=smith(A); factors=[x for x in d if x>1]
        assert len(d)==len(B) and prod(factors)==prod(ms)
        for p in [2,3,5,7,11]:
            assert len(B)-modrank(A,p)==sum(m%p==0 for m in ms)
        # The selected examples have invariant factors [6] for 2+3,
        # and [2,4] for 2+4; singletons recover the exact m.
        expected=[6] if ms==[2,3] else ms
        assert factors==expected
        print('Moore wedge',ms,'flags',len(B),'edges',len(E),'class sizes',shape,'Smith',factors)
    print('Two-factor arbitrary box selections, integer Smith audit:',two_factor_test())
    print('PASS')
