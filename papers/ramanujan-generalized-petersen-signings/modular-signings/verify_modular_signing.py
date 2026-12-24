"""Exact replay of the modular-group signing bound; requires SymPy only for the unsigned polynomial audit."""
from collections import deque, Counter
from itertools import permutations
from sympy import Matrix, Poly, Rational, symbols, factor_list

def pmul(a,b): return tuple(a[i] for i in b)
def pinv(a): return tuple(a.index(i) for i in range(len(a)))
def pgroup(u,v):
    one=tuple(range(len(u))); t=pmul(u,v)
    inv=pinv(t)
    def mul(a,b): return pmul(a,b)
    return one,u,v,t,inv,mul

def modgroup(p):
    def norm(a):
        a=tuple(x%p for x in a)
        return min(a,tuple(-x%p for x in a))
    def mul(a,b):
        x,y,z,w=a; r,s,t,u=b
        return norm((x*r+y*t,x*s+y*u,z*r+w*t,z*s+w*u))
    one=norm((1,0,0,1)); u=norm((0,-1,1,0)); t=norm((1,1,0,1))
    return one,u,mul(u,t),t,norm((1,-1,0,1)),mul

def group(data):
    one,u,v,t,ti,mul=data
    assert mul(u,u)==one and mul(mul(v,v),v)==one
    assert mul(u,v)==t and mul(t,ti)==one
    el=[one]; index={one:0}
    for g in el:
        for h in (u,t,ti):
            q=mul(g,h)
            if q not in index:index[q]=len(el);el.append(q)
    maps=[[index[mul(g,h)] for g in el] for h in (u,v,t,ti)]
    return el,maps

def add(*A):
    r=Counter()
    for c,row in A:
        for j,v in row.items():r[j]+=c*v
    return {j:v for j,v in r.items() if v}

def compose(A,B,i):
    return add(*[(v,B[j]) for j,v in A[i].items()])

def tr(A):
    B=[{} for _ in A]
    for i,row in enumerate(A):
        for j,x in row.items(): B[j][i]=x
    return B

def replay(name,data,expected,ramanujan=False):
    el,(u,v,t,ti)=group(data); n=len(el); assert n==expected
    I=[{i:1} for i in range(n)]
    U,V,T,Ti=[[{j:1} for j in a] for a in (u,v,t,ti)]
    A=[add((1,U[i]),(1,T[i]),(1,Ti[i])) for i in range(n)]
    assert all(len(row)==3 and i not in row and set(row.values())=={1} for i,row in enumerate(A))
    assert A==tr(A)
    M=[add((-1,U[i]),(1,T[i]),(1,Ti[i])) for i in range(n)]
    B=[add((2,T[i]),(-1,U[i])) for i in range(n)]
    Bt=tr(B)
    K=[add((1,B[i]),(-1,Bt[i])) for i in range(n)]
    S=[add((1,I[i]),(1,V[i]),(1,compose(V,V,i))) for i in range(n)]
    SU=[compose(S,U,i) for i in range(n)]
    Kt,St,SUt=tr(K),tr(S),tr(SU)
    for i in range(n):
        assert add((2,M[i]),(-1,B[i]),(-1,Bt[i]))=={}
        assert add((1,compose(Bt,B,i)),(-7,I[i]),(2,S[i]))=={}
        assert add((84,I[i]),(-12,compose(M,M,i)),(-3,compose(Kt,K,i)),(-4,compose(St,S,i)),(-4,compose(SUt,SU,i)))=={}
    print(name, n, 'exact SOS rows PASS')
    if ramanujan:
        x=symbols('x'); mat=Matrix(n,n,lambda i,j:A[i].get(j,0))
        _,factors=factor_list(mat.charpoly(x).as_expr())
        for f,multiplicity in factors:
            pp=Poly(f,x)
            if pp in (Poly(x-3,x),Poly(x+3,x)):continue
            assert pp.count_roots(-Rational(14,5),Rational(14,5))==pp.degree(), (name,f)
        assert Rational(14,5)**2<8
        print(name,'unsigned Ramanujan exact factor and root counts',factors)
    if name=='S4':
        # Independent integer sharpness witness from arbitrary basis column of (M²-7I) kernel.
        dense=Matrix(n,n,lambda i,j:M[i].get(j,0))
        assert (dense*dense-7*Matrix.eye(n)).nullspace()
        print('S4 exact sharpness eigenspace verified')

cases=[('A4',pgroup((1,0,3,2),(1,2,0,3)),12,True),
       ('S4',pgroup((0,1,3,2),(1,2,0,3)),24,True),
       ('A5',pgroup((1,0,3,2,4),(0,2,4,3,1)),60,True)]
for p in (5,7,11,13,17,19):cases.append((f'PSL(2,{p})',modgroup(p),p*(p*p-1)//2,p<=7))
for c in cases:replay(*c)
print('all independent checks PASS')
