#!/usr/bin/env python3
"""Exact small-size audits; general stabilizer arguments are in the paper."""
from fractions import Fraction as F
from itertools import product

def basis(n,eps):
    return [{(i,j):1,(j,i):eps} if i!=j else {(i,i):1}
            for i in range(n) for j in range(i+(eps<0),n)]

def coeff(n,eps):
    S=basis(n,eps)
    for j,k in product(range(len(S)),repeat=2):
        v={}
        for (b,m),x in S[j].items():
            for (z,a),y in S[k].items():
                if m==z:v[a*n+b]=v.get(a*n+b,0)+x*y
        for i,z in v.items():
            if z:yield (i,j,k),z

def rank(rows,p):
    piv={}
    for row in rows:
        w={k:z%p for k,z in row.items() if z%p}
        while w:
            i=min(w); c=w[i]
            if i not in piv:
                piv[i]={j:(z*pow(c,-1,p))%p for j,z in w.items()}
                break
            for j,z in piv[i].items():
                v=(w.get(j,0)-c*z)%p
                if v:w[j]=v
                else:w.pop(j,None)
    return len(piv)

def audit(n,eps,p):
    C=dict(coeff(n,eps)); b=len(basis(n,eps))
    d=[n*n,b,b]; N=sum(x*x for x in d)
    rows={}
    off=0
    for leg,D in enumerate(d):
        for key,x in C.items():
            col=key[leg]
            for i in range(D):
                k=key[:leg]+(i,)+key[leg+1:]
                row=rows.setdefault(k,{})
                row[off+i*D+col]=x
        off+=D*D
    null=N-rank(rows.values(),p)
    wanted=2*n*n if n==3 and eps<0 else n*n+1
    assert null==wanted,(n,eps,p,null,wanted)
    print(n,eps,p,len(rows),null)

for n,eps in [(2,1),(3,1),(4,1),(5,1),(3,-1),(4,-1),(5,-1)]:
    for p in (101,1009):audit(n,eps,p)

# The rank of the form slice at every possible diagonal/skew normal form.
checks=0
for n in range(2,10):
 for eps in (-1,1):
    B=basis(n,eps)
    for r in range(0,n+1, 2 if eps<0 else 1):
        if eps>0:S={(i,i):1 for i in range(r)}
        else:S={(i,i^1):(1 if i%2==0 else -1) for i in range(r)}
        cols=[]
        for T in B:
            C={}
            for (i,u),v in S.items():
                for (w,j),z in T.items():
                    if u==w:C[i*n+j]=v*z
            cols.append(C)
        k=n-r
        want=len(B)-k*(k+eps)//2
        assert rank(cols,101)==want
        checks+=1
print('Exact slice ranks:',checks)

def whitening(n,eps):
    B=basis(n,eps)
    D=n*n
    norm=[len(v) for v in B]
    S={}
    for (i,j,k),x in coeff(n,eps):S.setdefault((j,k),{})[i]=x
    G=[[F(0) for _ in range(D)] for _ in range(D)]
    for (j,k),v in S.items():
      for a,b in product(v,repeat=2):G[a][b]+=F(v[a]*v[b],norm[j]*norm[k])
    diag=tuple(i*(n+1) for i in range(n))
    la=G[1][1];lb=sum(G[0][j] for j in diag)
    assert la>0 and lb>0
    assert all(G[i][j]==int(i==j)*la+(lb-la)*int(i in diag and j in diag)/n for i,j in product(range(D),repeat=2))
    def inner(v,w):
        return sum(F(a*w.get(i,0),la) for i,a in v.items())+(1/lb-1/la)*sum(v.get(i,0) for i in diag)*sum(w.get(i,0) for i in diag)/n
    for side in (0,1):
      for j,k in product(range(len(B)),repeat=2):
        v=F(0)
        for l in range(len(B)):
            a,b=((j,l),(k,l)) if side==0 else ((l,j),(l,k))
            v+=inner(S.get(a,{}),S.get(b,{}))/norm[l]
        assert v==F(D*norm[j],len(B))*int(j==k)
    print('Exact whitening:',n,eps,'matrix eigenspaces',la,lb)
for n in range(2,7):
    whitening(n,1)
    if n>=3:whitening(n,-1)

# Independent full-group checks: all 576 basis trilinears, the Hodge
# product identity, and volume covariance on elementary invertible changes.
from itertools import combinations, permutations

def m4(fn):
    return tuple(tuple(fn(i,j) for j in range(4)) for i in range(4))

def e4(i,j):
    return m4(lambda u,v:int(i==u and j==v))

def mt(a):
    return m4(lambda i,j:a[j][i])

def mm(a,b):
    return m4(lambda i,j:sum(a[i][k]*b[k][j] for k in range(4)))

def tr4(a):
    return sum(a[i][i] for i in range(4))

def sl4(a):
    return m4(lambda i,j:F(tr4(a),2)*int(i==j)-a[j][i])

def sign(seq):
    return (-1)**sum(x>y for k,x in enumerate(seq) for y in seq[k+1:])

def hodge(a):
    def entry(i,j):
        if i==j:return 0
        k,l=[u for u in range(4) if u not in (i,j)]
        return sign((i,j,k,l))*a[k][l]
    return m4(entry)

def det4(a):
    from math import prod
    return sum(sign(pi)*prod(a[j][pi[j]] for j in range(4)) for pi in permutations(range(4)))

b4=[m4(lambda u,v:int((u,v)==(i,j))-int((u,v)==(j,i)))
    for i,j in combinations(range(4),2)]
checks_hodge=0
for S,T in product(b4,repeat=2):
    ST=mm(S,T)
    SU=mm(hodge(S),hodge(T))
    assert SU==sl4(ST) and hodge(hodge(S))==S
    for i,j in product(range(4),repeat=2):
        A=e4(i,j)
        assert sl4(sl4(A))==A
        assert tr4(mm(A,ST))==tr4(mm(sl4(A),SU))
        checks_hodge+=1

# Avoid rational inverses: multiply the volume covariance by P^T and P.
gens=[m4(lambda i,j:int(i==j)+2*int((i,j)==(u,v)))
      for u,v in product(range(4),repeat=2) if u!=v]
for u,v in combinations(range(4),2):
    pi=list(range(4));pi[u],pi[v]=pi[v],pi[u]
    gens.append(m4(lambda i,j:int(i==pi[j])))
for u in range(4):
    gens.append(m4(lambda i,j:int(i==j)*(3 if i==u else 1)))
for P,S in product(gens,b4):
    lhs=mm(mm(mt(P),hodge(mm(mm(P,S),mt(P)))),P)
    rhs=m4(lambda i,j:det4(P)*hodge(S)[i][j])
    assert lhs==rhs

assert (10**2,10*9//2,10*9//2)==(2**2*5**2,3*15,3*15)
assert 10**2-1 != (2**2-1)+(5**2-1)
print('Full Hodge checks:',36,'products,',checks_hodge,'trilinears,',
      len(gens)*len(b4),'volume covariances')
