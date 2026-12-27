from itertools import product
from math import isqrt
from sympy import Matrix, ZZ, nextprime
from sympy.matrices.normalforms import smith_normal_form
def plan(k):
    a=[1]; rel=[]
    for bit in bin(k)[3:]:
        i=len(a)-1;a.append(a[i]*2);rel.append((i+1,len(a),i+1))
        if bit=='1':
            i=len(a)-1;a.append(a[i]+1);rel.append((i+1,len(a),1))
    assert a[-1]==k
    return len(a),[(0,i,i) for i in range(1,len(a)+1)]+rel
def choose(klist):
    plans=list(map(plan,klist))
    p=int(nextprime(isqrt(max(2*len(plans),1+max(l for l,_ in plans))-1)))
    q=int(nextprime(max(p,isqrt(2*sum(l for l,_ in plans)-1))))
    return p,q,plans
def construct(klist):
    p,q,plans=choose(klist);P,Q=p*p,q*q;n=P*Q
    # choose local cosets by residues modulo p and q; each list contains p^2 or q^2 leaves.
    def subs(r):
        return [[(a+r*u,b+r*v) for u,v in product(range(r),repeat=2)] for a,b in product(range(r),repeat=2)]
    L,R=subs(p),subs(q);eP=Q*pow(Q,-1,P);eQ=P*pow(P,-1,Q)
    def C(x,y):return tuple((eP*a+eQ*b)%n for a,b in zip(x,y))
    rows=[];cols=[];offset=0
    for t,(l,rel) in enumerate(plans):
        X,U=L[2*t],L[2*t+1]
        cols.extend((C(x, (0,0)),Q) for x in X[1:l+1]+U[1:l+1])
        for a,b,d in rel:
            y0,y1=R[offset][:2];offset+=1
            rows.extend(map(lambda xy:C(*xy),[(X[a],y1),(X[b],y0),(U[0],y1),(U[d],y0)]))
            cols.extend([(C((0,0),y1),P),(C(X[0],y0),p*q),(C(U[0],y0),p*q)])
        z=R[offset][0];offset+=1
        rows.extend([C(X[0],z),C(X[l],z)]);cols.append((C(X[0],z),p*q))
    assert len(set(rows))==len(rows)==len(cols)
    assert len(set((m,*[t%(n//m) for t in y]) for y,m in cols))==len(cols)
    A=Matrix([[int(all((a-b)%(n//m)==0 for a,b in zip(x,y))) for y,m in cols] for x in rows])
    return A,p,q
def invariants(G):
    a=list(G);r=[]
    # prime factor exponent sorting, padding with zeros, yields invariant factors.
    from sympy import factorint
    ps=set().union(*(factorint(x) for x in a))
    for p in ps:
        ex=sorted([factorint(x).get(p,0) for x in a])
        if not r:r=[1]*len(a)
        for i,e in enumerate(ex):r[i]*=int(p)**e
    return [x for x in r if x>1]
def main():
 tests=[[2],[3],[5],[7],[13],[19],[31],[47],[64],[255],[256],[4096],[65535],[123456789],[2,3],[6,6,12],[17,25,49],[12,18,36,60]]
 entries=0
 for K in tests:
    A,p,q=construct(K)
    S=smith_normal_form(A,domain=ZZ);diag=[abs(int(S[i,i])) for i in range(A.rows)]
    assert all(diag) and [x for x in diag if x>1]==invariants(K),(K,diag)
    assert 3**A.rows>=int(__import__('math').prod(K))**2
    entries+=A.rows**2
    print(K,p,q,A.rows,[x for x in diag if x>1],flush=True)
 print('PASS',len(tests),entries)
if __name__=='__main__':main()
