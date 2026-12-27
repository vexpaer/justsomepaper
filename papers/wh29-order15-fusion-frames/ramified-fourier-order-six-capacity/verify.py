"""Independent exact checks for centered C4/C6 capacity bounds."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
import ast, math, sympy as sp

def counts(exps,n):
    c=[0]*n
    for v in exps:c[v%n]+=1
    return c
# Reduction of exponent histograms in the exact cyclotomic quotient
def reduce_factory(n):
    x=sp.symbols('x');p=sp.Poly(sp.cyclotomic_poly(n,x),x)
    cc=list(reversed([int(i) for i in p.all_coeffs()]))
    d=len(cc)-1; basis=[]
    for k in range(n):
        if k<d:
            row=[0]*d;row[k]=1
        else:
            q=basis[-1];row=[0]+q[:-1];a=q[-1];row=[v-a*c for v,c in zip(row,cc)]
        basis.append(row)
    def redu(c):
        return tuple(sum(c[j]*basis[j][i] for j in range(n)) for i in range(d))
    return redu
ct=0
for A in range(2,25):
    N=A if A%2 else 2*A;red=reduce_factory(N)
    # tau is primitive at order N (odd tau=omega^inv2); even omega=tau^2.
    c6=[-r*r for r in range(A)]
    eps=(A//2)%2
    c4=[2*(r*r-eps*r) for r in range(A)] if A%2==0 else []
    cZ=[3*r*r for r in range(A)]
    for a,b in product(range(A),repeat=2):
        q=a*a-a*b+b*b
        y=red(counts([-r*r+2*r*(a-b)+a*b for r in range(A)],N))
        assert y==red(counts([z+q for z in c6],N));ct+=1
        if A%3==0:
            y=red(counts([3*r*r-2*r*(a+b)+a*b for r in range(A)],N))
            if (a+b)%3:assert not any(y)
            else:assert y==red(counts([z-q//3 for z in cZ],N))
        else:
            inv=pow(3,-1,N)
            y=red(counts([3*r*r-2*r*(a+b)+a*b for r in range(A)],N))
            assert y==red(counts([z-inv*q for z in cZ],N))
        ct+=1
        if not A%2:
            y=red(counts([2*(r*r-r*(a+b))+a*b for r in range(A)],N))
            if (a+b)%2!=eps:assert not any(y)
            else:assert y==red(counts([z-(a*a+b*b-eps)//2 for z in c4],N))
            ct+=1
        z=red(counts([a*b-2*r*b for r in range(A) if (2*r-a)%A==0],N))
        T=(1 if A%2 else 2 if (a%2==b%2==0) else 0)
        assert z==red([T]+[0]*(N-1));ct+=1
print('Exact cyclotomic trace identities',ct,'PASS')

# independent polynomial computations in Z[sqrt3], Laurent exponents in t,a.
def mult(P,Q):
    R={}
    for (i,j),(a,b) in P.items():
        for (k,l),(c,d) in Q.items():
            key=(i+k,j+l);x,y=R.get(key,(0,0))
            R[key]=(x+a*c+3*b*d,y+a*d+b*c)
    return {k:v for k,v in R.items() if v!=(0,0)}
def bound_piece(s,c,M,t,C,frequency=3):
    # frequencies ±1 are Zauner for c>0; order6 ±3, else independent ±1
    p={(0,0):(s,0)}
    if c==0:
        p[(1,0)]=(1,0);p[(-1,0)]=(1,0)
    else:
        p[(1,0)]=p[(-1,0)]=(1,0) if c==1 else (0,1)
        p[(-3,1)]=p[(3,-1)]=(1,0)
    p2=mult(p,p);p4=mult(p2,p2)
    ab=lambda ab:F(abs(ab[0]))+F(7,4)*abs(ab[1])
    m2=p2.get((0,0),(0,0))[0]
    m4=p4[(0,0)][0]-sum(ab(v) for (k,l),v in p4.items() if k==0 and l!=0)
    e2=sum(abs(k)*ab(v) for (k,l),v in p2.items() if k)
    e4=sum(abs(k)*ab(v) for (k,l),v in p4.items() if k)
    M,t,C=F(M),F(t),F(C)
    c0=M*t*(M+2*t)/(2*(M+t)**2)
    c1=(M*M+2*M*t+3*t*t)/(2*t*(M+t)**2)
    c2=1/(2*t*(M+t)**2)
    # Polynomial identity, independent symbolic expansion
    x=sp.symbols('x')
    assert sp.expand((M-x)*(x-t)**2*(x+M+2*t)-2*t*(M+t)**2*(c0+c1*x*x-c2*x**4-x))==0
    return c0+c1*m2-c2*m4,C*(c1*e2+c2*e4),(m2,m4,e2,e4)
def blend(A):
    return tuple(sum(F(w)*p[j] for w,p in A) for j in [0,1])
a=bound_piece(1,1,5,F(19,10),1)
b1=bound_piece(2,1,6,F(23,10),2);b2=bound_piece(0,1,4,F(17,10),F(4,3))
c1=bound_piece(1,3,F(13,2),F(27,10),F(7,4));c2=bound_piece(1,0,3,F(12,10),F(21,4))
d1=bound_piece(2,3,F(15,2),F(29,10),F(7,2));d3=bound_piece(0,3,F(11,2),F(26,10),F(7,3))
assert a[2]==(5,53,56,2000)
assert b1[2]==(8,140,72,3760) and b2[2]==(4,28,40,912)
assert c1[2]==(9,139,85,5090) and c2[2]==(3,19,8,104)
assert d1[2]==(12,298,104,8392) and d3[2]==(8,90,66,2808)
# read literal constants only, do not execute submitted verifier
def literal(path,name):
    for t in ast.parse(open(path).read()).body:
        if isinstance(t,ast.Assign) and any(isinstance(k,ast.Name) and k.id==name for k in t.targets):return ast.literal_eval(t.value)
    raise KeyError(name)
cos=literal('verify_round313.py','COS_CERTS');shift=literal('verify_round313.py','SHIFT_CERTS');D=100000
for k,(a0,q,expect) in cos.items():
    P=Counter({0:a0[0]*D,1:-D*D})
    for j,u in enumerate(a0[1:],1):P[2*j]=u*D
    for i,v in enumerate(q):
        P[0]-=v*v
        for j,w in enumerate(q[i+1:],i+1):P[j-i]-=2*v*w
    assert P[0]-sum(abs(v) for j,v in P.items() if j)==expect>0
for k,(b,qp,qm,ep,em) in shift.items():
    for sign,q,ex in [(1,qp,ep),(-1,qm,em)]:
        P=Counter({j:v*D for j,v in enumerate(b)})
        P[0]-=D*(1+sign*D);P[1]-=sign*141421*D
        for i,v in enumerate(q):
            P[0]-=v*v
            for j,w in enumerate(q[i+1:],i+1):P[j-i]-=2*v*w
        assert P[0]-sum(abs(v) for j,v in P.items() if j)==ex>0
print('Independent Laurent moment and positive SOS replays PASS')
a16=cos['Cos_deg16'][0];sa16=sum(abs(k)*j for j,k in enumerate(a16))
d4=(F(2*a16[0],D),F(28*sa16,D))
rows=[('A',a[:2],5,{1,5},[5]),('B',blend([(F(1,4),b1),(F(3,4),b2)]),6,{2,4},[5]),('C',blend([(F(1,3),c1),(F(2,3),c2)]),7,{3},[5,6]),('D',blend([(F(1,12),d1),(F(2,12),(2,21)),(F(3,12),d3),(F(6,12),d4)]),8,{0},[5,6])]
for name,(I,E),loss,res,thresholds in rows:
    out=[]
    for t in thresholds:
        # report least per residue and uniform threshold (not merely first of union).
        ends={r:next(n for n in range(2,5000) if n%6==r and 5*n>loss and (5*n-loss)**2>t*(I*n+E)**2) for r in res}
        out.append((t,ends))
    print('C6',name,'I=',I,'E=',E,'limit>',float(25/I**2),out)
for name,(a0,_,_) in cos.items():
    sa=sum(abs(k)*j for j,k in enumerate(a0));a0=F(a0[0],D);sa=F(sa,D);s=F(141422,D)
    a=next(n for n in range(2,2000) if n%4==2 and (F(3*n-2,4)/(F(n,8)+s*(a0*n+2*sa)/4))**2>4)
    print('C4 disjoint',name,a)
    for nm,(b,_,_,_,_) in shift.items():
        sb=F(sum(abs(k)*j for j,k in enumerate(b)),D);b0=F(b[0],D)
        thr=[next(n for n in range(4,2000,4) if (F(3*n-5,4)/((b0*n+2*sb+s*(a0*n+4*sa))/8))**2>t) for t in [6,8]]
        print('C4 nested',name,nm,thr)
