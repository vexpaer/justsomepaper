"""Exact rational tests for the normalized objective, metric correction,
cycle resolvent identity, and affine potential inequalities."""
from itertools import combinations
from random import Random
import sympy as sp
R=sp.Rational
rng=Random(42)
counts={}
def check(cond,tag,number=1):
    assert cond,tag
    counts[tag]=counts.get(tag,0)+number
def dot(a,b):return (a.T*b)[0]
def sq(a):return a.applyfunc(lambda x:x*x)
def mult(a,b):return a.multiply_elementwise(b)
def run(n,S,trial=0):
    edges=list(combinations(range(n),2));N=len(edges)
    A=sp.zeros(n,N);D=sp.zeros(n,N)
    for t,(i,j) in enumerate(edges):
        A[i,t]=A[j,t]=1;D[i,t]=S[i,j];D[j,t]=-S[i,j]
    d=D*sp.ones(N,1);Pn=sp.eye(n)-sp.ones(n,n)/n;P=sp.eye(N)-sp.ones(N,N)/N
    M=2*sp.eye(N)-(A.T*A)/n
    B=P/2+(A.T*Pn*A)/(2*(n+2));C=D*P
    K=D*A.T
    G=C*B*C.T
    G0=2*G/n+sp.ones(n,n)/n; Gi=2*(G0.inv()-sp.ones(n,n)/n)/n
    L=B-B*C.T*Gi*C*B;y=-B*C.T*Gi*d
    check(all(abs(x)==1 for x in d),'scores',n)
    check(M*B==P and B*M==P,'metric inverse',2*N*N)
    check(K==sp.diag(*d)+S,'K',n*n)
    check(G==n*Pn/2-d*d.T/(2*N)+K*Pn*K.T/(2*(n+2)),'G identity',n*n)
    check(G*Gi==Pn,'inverse',n*n)
    check(D*y==-d and sum(y)==0,'divergence',n+1)
    check(L==L.T and C*L==sp.zeros(n,N) and P*L==L and L*M*L==L and L*M*y==sp.zeros(N,1),'projector',3*N*N+n*N+N)
    ell=M*P*sq(y)+2*mult(y,M*y);z0=-L*ell/2
    check(D*z0==sp.zeros(n,1) and sum(z0)==0,'second correction',n+1)
    check(4*dot(z0,M*z0)+4*dot(ell,z0)==-dot(ell,L*ell),'quadratic optimum')
    h=lambda q:dot(q,M*q)
    H=lambda q:4*h(q)+4*dot(M*q,P*sq(q))+h(P*sq(q))
    F=lambda q:H(q)/(1+dot(q,q)/N)**2
    for _ in range(2):
        z=L*sp.Matrix([R(rng.randrange(-5,6),17) for _ in edges])
        check(dot(y,M*z)==0 and D*z==sp.zeros(n,1),'orthogonality',n+1)
        check(4*h(z)+4*dot(ell,z)==4*h(z-z0)-dot(ell,L*ell),'completed square')
        q=y+z; f=(2*q+P*sq(q))/(1+dot(q,q)/N)
        ff=sq(sp.ones(N,1)+q)/(1+dot(q,q)/N)-sp.ones(N,1)
        check(f==ff and sum(f)==0 and h(f)==F(q),'normalization',N+2)
        # derivative of polynomial H from five exact samples; extract linear coefficient via central difference
        w=L*sp.Matrix([rng.randrange(-3,4) for _ in edges])
        deriv=(8*(H(q+w)-H(q-w))-(H(q+2*w)-H(q-2*w)))/12
        grad=8*M*q+4*M*P*sq(q)+8*mult(q,M*q)+4*mult(q,M*P*sq(q))
        check(deriv==dot(grad,w),'gradient')
    # first directed triangle and exact updated G
    tri=next(((i,j,k) for i,j,k in combinations(range(n),3) if S[i,j]==S[j,k]==S[k,i]),None)
    if tri:
        i,j,k=tri
        if S[i,j]<0:j,k=k,j
        E=sp.zeros(n)
        for a,b in [(i,j),(j,k),(k,i)]:E[a,b]=-2;E[b,a]=2
        K1=K+E
        DG=(E*K.T+K*E.T+E*E.T)/(2*(n+2));G1=G+DG
        check(G1==n*Pn/2-d*d.T/(2*N)+K1*Pn*K1.T/(2*(n+2)),'cycle update',n*n)
        Gi1=2*((2*G1/n+sp.ones(n,n)/n).inv()-sp.ones(n,n)/n)/n
        lam=Gi*d; v=K.T*lam; w=DG*lam
        check(dot(d,(Gi1-Gi)*d)==-dot(lam,w)+dot(w,Gi1*w),'resolvent')
        check(dot(E.T*lam,v)==-2*sum(lam[a]*v[b]-lam[b]*v[a] for a,b in [(i,j),(j,k),(k,i)]),'oriented area')
        # exact potential averaging identity using bounded rational weights and finite path lengths
        u=n*lam
        adj=[[j for j in range(n) if S[i,j]>0] for i in range(n)]
        p=[R(0)]*n; history=[p]
        for t in range(7):
            nxt=p.copy()
            for a in range(n):
                for b in adj[a]:
                    nxt[b]=min(nxt[b],p[a]+u[a]*v[b]-u[b]*v[a])
            for a in range(n):
                for b in adj[a]:
                    check(nxt[b]<=p[a]+u[a]*v[b]-u[b]*v[a],'Bellman inequality')
            p=nxt;history.append(p)
        phi=[sum(h[j] for h in history[:-1])/7 for j in range(n)]
        for a in range(n):
            for b in adj[a]:
                check(phi[b]-phi[a]<=u[a]*v[b]-u[b]*v[a]-history[-1][b]/7,'potential averaging')
    return tri
for n in [4,6,8,10]:
    S=sp.Matrix(n,n,lambda i,j:0 if i==j else (1 if 0<(j-i)%(n+1)<=n//2 else -1))
    for t in range(10):
        tr=run(n,S,t)
        triangles=[(i,j,k) for i,j,k in combinations(range(n),3) if S[i,j]==S[j,k]==S[k,i]]
        if triangles:
            i,j,k=rng.choice(triangles)
            for a,b in [(i,j),(j,k),(k,i)]: S[a,b]=-S[a,b];S[b,a]=-S[b,a]
print('PASS',counts,'total',sum(counts.values()))
