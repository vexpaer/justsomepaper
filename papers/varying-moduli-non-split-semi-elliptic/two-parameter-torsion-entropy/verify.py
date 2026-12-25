#!/usr/bin/env python3
"""Exact CRT incidence and integer graph-elimination checks."""
from collections import Counter, defaultdict
from itertools import product
from math import comb, prod
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def point(a,b,p,q):
    P,Q=p*p,q*q
    return tuple((u+P*((v-u)*pow(P,-1,Q)%Q))%(P*Q) for u,v in zip(a,b))
def leaf(p,d,i):
    return (d//p+p*(i//p), d%p+p*(i%p))
def residue(z,m): return tuple(t%m for t in z)
def box_point(p,q,D,F): return point(leaf(p,D,0),leaf(q,F,0),p,q)
def hentry(i,j): return (-1)**((i&j).bit_count()%2)
def clean(d): return {x:v for x,v in d.items() if v}
def axpy(a,b,c):
    out=a.copy()
    for k,v in b.items(): out[k]=out.get(k,0)+c*v
    return clean(out)
def unit_elim(rows,locals_):
    """Integer elimination on local variables; retain common X only."""
    rows=[r.copy() for r in rows]; free=0; pivots=0
    for c in locals_:
        v=next((r for r in rows if c in r),None)
        if v is None:
            free+=1;continue
        assert abs(v[c])==1
        rows.remove(v); pivots+=1
        rows=[axpy(r,v,-r.get(c,0)//v[c]) if c in r else r for r in rows]
        assert all(c not in r for r in rows)
    return rows,free,pivots

def smith(rows,cols):
    if not rows or not cols:return []
    a=Matrix([[r.get(c,0) for c in cols] for r in rows]);d=smith_normal_form(a,domain=ZZ)
    return [abs(int(d[i,i])) for i in range(min(d.rows,d.cols)) if abs(int(d[i,i]))>1]

def lower(p,q,full=False):
    P,Q=p*p,q*q;n=P*Q;assert P<Q
    t=min(P,Q//P);k=max(2,1<<(t.bit_length()-1));m=min(P-1,Q//k);g=P//k
    assert k*m<=Q and g*k+1<=Q
    X={residue(leaf(p,D,j),P):('X',D,j) for D in range(g*k) for j in range(1,m+1)}
    allrows=[];allcols=list(X.values());totalrows=0; tests=0; rawchecks=0
    allpts=set(); reduced=[]; checks=0
    for j in range(1,m+1):
      for r in range(k):
        F=(j-1)*k+r
        Y={residue(leaf(q,F,i+1),Q):('Y',i) for i in range(g*k)}
        B={residue(box_point(p,q,D,F),p*q):('B',D) for D in range(g*k)}
        points=[]
        for G in range(g):
          for i in range(k):
            D=G*k+i;sign=hentry(r,i)
            a,b= (j,0) if sign==1 else (0,j)
            points.append(point(leaf(p,D,a),leaf(q,F,G*k+i+1),p,q))
            points.append(point(leaf(p,D,b),leaf(q,F,G*k+(i+1)%k+1),p,q))
          points.append(point(leaf(p,G*k,0),leaf(q,F,0),p,q))
        assert len(points)==g*(2*k+1)
        assert len(set(points))==len(points) and all(z not in allpts for z in points);allpts.update(points)
        rows=[]
        for z in points:
          # CRT reconstruction uses only global congruences, not assumed gadget.
          row={}
          for a,val in [(P,X),(Q,Y),(p*q,B)]:
            v=val.get(residue(z,a));tests+=1
            if v is not None:row[v]=1 if v[0]!='B' else -1
          if full:
            for mod,cols in [(P,X),(Q,Y),(p*q,B)]:
              for zz,v in cols.items():
                assert (residue(z,mod)==zz)==(v in row);rawchecks+=1
          rows.append(row)
        got,free,pivots=unit_elim(rows,list(Y.values())+list(B.values()))
        assert not free and pivots==len(Y)+len(B) and len(got)==g
        target=[{('X',G*k+i,j):hentry(r,i) for i in range(k)} for G in range(g)]
        for a in got:
            if a in target:target.remove(a)
            else:
                b={x:-v for x,v in a.items()}
                assert b in target;target.remove(b)
            reduced.append(a);checks+=1
        assert not target
        totalrows+=len(rows)
        if p==2:
            # Rename local vertices so an independent full-SNF calculation cannot alias them.
            allrows.extend({(v if v[0]=='X' else (F,)+v):z for v,z in rr.items()} for rr in rows)
            allcols.extend([(F,)+v for v in list(Y.values())+list(B.values())])
    h=g*k*m*(2*k+1)
    assert h==totalrows and h<=n*n
    d=k.bit_length()-1;want=Counter({2**i:g*m*comb(d,i) for i in range(1,d+1)})
    H=[[hentry(i,j) for j in range(k)] for i in range(k)]
    for i in range(k):
      for j in range(k):assert sum(H[i][l]*H[j][l] for l in range(k))==(k if i==j else 0)
    if k<=32:
      Hv=smith([dict(enumerate(r)) for r in H],list(range(k)))
      assert Counter(Hv)==Counter({2**i:comb(d,i) for i in range(1,d+1)})
    if p==2: assert Counter(smith(allrows,allcols))==want
    # independent SNF on each actual reduced family of k rows.
    if k<=16:
      for j in range(1,m+1):
       for G in range(g):
        v=[('X',G*k+i,j) for i in range(k)]
        rr=[row for row in reduced if row and all(c in v for c in row)]
        assert len(rr)==k and Counter(smith(rr,v))==Counter({2**i:comb(d,i) for i in range(1,d+1)})
    assert prod(a**b for a,b in want.items())==k**(k*g*m//2)
    print(f"lower p={p} q={q} k={k} g={g} m={m} n={n} h={h} log2ord={d*k*g*m//2} checks={tests} brute={rawchecks} reduced={checks}")
    return tests,rawchecks,checks

def forest_reduction(edges,vertices):
    """Independent signed graph route: edge relation X+potential(Y)-potential(B)."""
    adj=defaultdict(list)
    for i,(u,v,X,D) in enumerate(edges):
        if u==v:continue
        adj[u].append((v,i,1));adj[v].append((u,i,-1))
    values={};tree=set();roots=0
    # Ground 0 first, and every other connected component leaves one free root.
    for root in [0]+list(vertices):
      if root in values:continue
      values[root]={};roots+=root!=0;Q=[root]
      for u in Q:
       for v,i,sign in adj[u]:
        if v not in values:
         _,_,X,_=edges[i];values[v]=axpy(values[u],X,sign)
         tree.add(i);Q.append(v)
    out=[]
    for i,(u,v,X,D) in enumerate(edges):
      if i not in tree:out.append(axpy(axpy(X,values[u],1),values[v],-1))
    return out,roots,len(tree)

def random_checks():
    rng=Random(9171817);tested=0;rels=0;cmp=0;p,q=2,3;P,Q=p*p,q*q;n=P*Q
    for case in range(180):
      # random truncated CRT selection, selected Y/B across independent right blocks.
      dset=range(P);Fset=range(1+rng.randrange(3))
      X={residue(leaf(p,D,j),P):('X',D,j) for D in dset for j in range(P) if rng.randrange(3)}
      allrows=[];alllocals=[];allred=[]
      for F in Fset:
        Y={residue(leaf(q,F,i),Q):('Y',F,i) for i in range(Q) if rng.randrange(3)}
        B={residue(box_point(p,q,D,F),p*q):('B',F,D) for D in dset if rng.randrange(3)}
        local=list(Y.values())+list(B.values());alllocals+=local
        pts=rng.sample(list(product(dset,range(P),range(Q))),rng.randrange(1,26))
        edge=[];rows=[]
        for D,j,i in pts:
          z=point(leaf(p,D,j),leaf(q,F,i),p,q)
          a,b,c=X.get(residue(z,P)),Y.get(residue(z,Q)),B.get(residue(z,p*q))
          rr={a:1} if a else {}
          edge.append((b or 0,c or 0,rr.copy(),D))
          if b:rr[b]=1
          if c:rr[c]=-1
          rows.append(rr);cmp+=3
        reduced,roots,np=forest_reduction(edge,local)
        assert roots+np==len(local)
        for rr in reduced:
            assert all(abs(v)==1 for v in rr.values()) and sum(v*v for v in rr.values())<=2*P+2
            rels+=1
        allrows+=rows;allred+=reduced
      aa=smith(allrows,list(X.values())+alllocals);bb=smith(allred,list(X.values()))
      assert aa==bb
      tested+=1
    print(f"random CRT graph selections={tested}, residue checks={cmp}, non-tree constraints={rels}, all exact SNF matched")

if __name__=='__main__':
    total=[0,0,0]
    for p,q in [(2,3),(2,5),(3,5),(3,7),(3,11),(5,7),(5,13),(5,23),(7,11),(7,31)]:
      for i,v in enumerate(lower(p,q,full=p<=3)):total[i]+=v
    random_checks()
    print("TOTAL lower CRT label checks, independent full comparisons, residual relations",*total)
