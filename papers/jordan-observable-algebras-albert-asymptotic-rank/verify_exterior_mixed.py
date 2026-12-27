"""Exact exterior mixed-trace and quaternionic five-grade certificates."""
from fractions import Fraction as F
from itertools import product
from math import lcm, prod
from collections import Counter
import sympy as s

def power_gt(factors):
    d=lcm(*(e.denominator for _,e in factors))
    p=Counter()
    for b,e in factors:
        assert b>0
        b=F(b); k=int(e*d)
        for m,sgn in [(b.numerator,1),(b.denominator,-1)]:
            for r,j in s.factorint(m).items():
                p[int(r)]+=int(j)*k*sgn
    return prod(r**e for r,e in p.items() if e>0)>prod(r**(-e) for r,e in p.items() if e<0)

def check_entropy(weights, factors):
    assert sum(weights)==1 and min(weights)>=0
    return power_gt(factors+[(w,-w) for w in weights if w])


support=sorted({(k-i,i+j,-j-k) for i,j,k in product(range(2),repeat=3)})
assert support==[(-1,1,0),(-1,2,-1),(0,0,0),(0,1,-1),(0,2,-2),(1,0,-1),(1,1,-2)]
rows=[(leg,grade) for leg in range(3) for grade in sorted({u[leg] for u in support})]
A=s.Matrix([[int(u[leg]==grade) for u in support] for leg,grade in rows])
K=s.Matrix([-1,1,1,0,-1,-1,1])
assert A.nullspace()==[K]
P=s.Matrix([F(int(i in (0,4,5)),3) for i in range(7)])
assert all(x==F(1,3) for x in A*P)
assert all(x==F(1,3) for x in A*(P+K/3))

# Exterior block values and their ordered seven-block certificates.
alt3=[(3,F(1)),(2,F(1,12))]
outer4=[(2,F(931,400))]
def B(n):
    if n==3:return alt3
    if n==4:return outer4
    r=n//2
    q=[(2,F(3,16))] if r==2 else [(r,F(1,4))]
    return [(2,F(1)),(r*(n-r),F(9,16))]+q
def V(n):
    if n==3:return [(9,F(3,4))]
    if n==4:return [(F(812,100),F(1))]
    if n==5:return [(F(1394,100),F(1))]
    return [(n*(n-1)//2,F(1))]

p=F(23,200)
assert check_entropy((p,1-2*p,p), [(2,F(-1))])
assert 1 + 2*p*F(3,4)+(1-2*p)*F(3,2)==F(931,400)

for d,e,p,low in [(2,2,(207,207,0,172,0,207,207),F(812,100)),
                    (3,2,(109,0,181,473,43,176,18),F(1394,100))]:
    P=[F(x,1000) for x in p]
    assert sum(P)==1
    X=B(d)+[(e,F(3,4))] if d!=2 else [(2,F(3,2))]
    Y=[(2,F(3,4)),(d,F(3,4))]
    U=[] if d==2 else V(d)
    W=[] # e=2, the pure 2-by-2 skew block is rank one.
    M=[(d*d*e,F(3,4))]
    vals=[X,Y,U,M,W,X,Y]
    if d==2:
        assert (P[2],P[4])==(0,0) and K[2]==1 and K[4]==-1
    else:
        # Fiber motion is nonnegative and the product is increasing.
        assert P[1]==0 and K[1]==1
        assert power_gt([(b,2*x) for b,x in Y]+U+[(b,-2*x) for b,x in X])
    for i in range(3):
        weights=[F(q) for q in (A*s.Matrix(P))[3*i:3*i+3]]
        assert check_entropy(weights,[(b,p0*x) for p0,val in zip(P,vals) for b,x in val]+[(low,F(-1))])

for n in range(6,32):
    d,e=n//2,(n+1)//2; C=n*(n-1)//2
    for u,v in [(d,e),(e,d)]:
        assert power_gt([(27,F(1)),(v,F(3,2)),(C,F(-3))]+V(v)+[(a,2*b) for a,b in B(u)])
assert power_gt([(3,F(1)),(2,F(-8,3)),(31,F(1,2)),(29,F(19,12)),(496,F(-1))])
for n in range(308,314):
    d=2*n//3
    assert (d*d*(n-d))**3>n**8
assert 64*313**6>27**3*314**5

# Same-point grade-zero lower bounds: Pfaffian plus the spin-five pairing.
assert check_entropy((F(1,5),F(3,5),F(1,5)),[(9,F(2,5)),(2,F(1,15)),(3,F(9,10)),(F(17533,1000),F(-1))])
assert power_gt([(3,F(1)),(2,F(-2,3)),(5,F(3,4)),(F(6317,1000),F(-1))])
assert F(17533+6317,1000)==F(2385,100)
for v,alpha,w1,w2,target in [(2,F(1753,100),F(237,1000),F(87,1000),F(4976,100)),
                            (4,F(2385,100),F(303,1000),F(65,1000),F(7821,100))]:
    w0=1-2*w1-2*w2
    lo,hi=max(F(0),6*(w1+w2)-2),min(3*w1,6*w2)
    for z in (lo,hi):
        q0,q1,q2,q3=1-3*w1-3*w2+z/2,3*w1-z,3*w2-z/2,z
        assert min(q0,q1,q2,q3)>=0
        assert check_entropy((w2,w1,w0,w1,w2),
            [(alpha,q0),(16*v,F(3,4)*q1),(F(812,100),q2),(2,F(931,400)*q3),
                (v,F(3,4)*q3),(target,F(-1))])

def unit(n,i,j):
    M=s.zeros(n);M[i,j]=1
    return M
def skew(n,i,j):return unit(n,i,j)-unit(n,j,i)
count=0
for n in range(4,9):
    for d in range(2,n-1):
        seen=set()
        for i,j,k in product(range(n),repeat=3):
            A0=unit(n,k,i);S0=skew(n,i,j);T0=skew(n,j,k)
            val=s.trace(A0*S0*T0)
            assert val==int(i!=j and j!=k)
            if val:
                g=(int(k>=d)-int(i>=d),int(i>=d)+int(j>=d),-int(j>=d)-int(k>=d))
                assert g in support
                # Check the same contraction in the symplectic G-self-adjoint model.
                if n<=6:
                    O=s.zeros(n); diag=A0.row_join(O).col_join(O.row_join(A0.T))
                    neg=O.row_join(O).col_join(T0.row_join(O))
                    pos=O.row_join(S0).col_join(O.row_join(O))
                    assert s.trace(diag*neg*pos+diag*pos*neg)==2*val
                seen.add(g)
            count+=1
        assert seen==set(support)
# Check the polynomial compensation symbolically and independently after imposing tr=0.
x=s.symbols('x:16');y=s.symbols('y:5');z,h=s.symbols('z h')
X=s.Matrix(4,4,x);X=X-s.trace(X)*s.eye(4)/4
C=s.Matrix([[y[0],y[1]],[y[2],-y[0]]]);O=s.zeros(2)
Y=C.row_join(y[3]*skew(2,0,1)).col_join((y[4]*skew(2,0,1)).row_join(C.T))
assert s.expand(s.trace(Y**3))==0
A0=h*X-h**3*z*s.eye(4)/2
B0=Y+h**3*z*s.eye(4)
assert s.expand(2*s.trace(A0)+s.trace(B0))==0
P=s.Poly(s.expand(2*s.trace(A0**3)+s.trace(B0**3)),h)
assert P.monoms()==[(9,),(5,),(3,)]
assert s.expand(P.coeff_monomial(h**3)-2*s.trace(X**3)-3*z*s.trace(Y**2))==0
print(f"{count} exact skew path contractions; full fiber, rank thresholds, symplectic trace, and four entropy endpoints verified.")
