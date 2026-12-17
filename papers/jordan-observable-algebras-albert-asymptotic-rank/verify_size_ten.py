"""Exact middle-grade, Pfaffian, and size-ten rank certificates."""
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

# For the symmetric-square product of 1+2 inputs, diagonals 1 and 2
# and two copies of the outer product 2^(3/4). For dimension 4 use 2+2.
a,b=F(2,125),F(34,125)
c=1-a-b
for marginal in [(a+c/2,b+c/2),(a,c,b)]:
    assert check_entropy(marginal,[(2,b+F(3,4)*c),(F(169,50),F(-1))])
a=F(23,200)
assert check_entropy((a,1-2*a,a),[(2,F(-1))])
assert F(5,2)-a==F(477,200)

# Exact seven-block support for tr(AST), split a=3+1.
support=sorted({(k-i,i+j,-j-k) for i,j,k in product(range(2),repeat=3)})
assert support==[(-1,1,0),(-1,2,-1),(0,0,0),(0,1,-1),(0,2,-2),(1,0,-1),(1,1,-2)]
rows=[(leg,grade) for leg in range(3) for grade in sorted({u[leg] for u in support})]
A=s.Matrix([[int(u[leg]==grade) for u in support] for leg,grade in rows])
kernel=s.Matrix([-1,1,1,0,-1,-1,1])
assert A.nullspace()==[kernel]
P=[F(x,1000) for x in (165,0,393,269,36,133,4)]
assert sum(P)==1
# Direction multiplier (B1^2 U0)/(B0^2 U1), using fixed lower bounds.
assert power_gt([(F(3),F(3,2)),(F(6),F(1)),(F(169,50),F(-2))])
assert P[1]==0 and kernel[1]==1  # Every allowed change has t>=0.
Bs=[(F(169,50),F(1)),(F(3),F(3,4)),(F(6),F(1)),
    (F(9),F(3,4)),(F(1),F(1)),(F(169,50),F(1)),(F(3),F(3,4))]
for i in range(3):
    y=A*s.Matrix(P)
    p_marginal=[F(x) for x in y[3*i:3*i+3]]
    assert check_entropy(p_marginal,[(x,e*p) for (x,e),p in zip(Bs,P)]+[(F(103,10),F(-1))])

# Recheck actual coefficient forms on all pairs/triples of basis matrices
# in the two-row/two-column/corner construction.
def unit(n,i,j):
    M=s.zeros(n); M[i,j]=1;return M
def sym(n,i,j):
    return unit(n,i,j) if i==j else unit(n,i,j)+unit(n,j,i)
basis_count=0
for n,d in [(2,1),(3,2),(4,3),(5,3)]:
    bit=lambda i:int(i>=d)
    for i,j,k in product(range(n),repeat=3):
        Au=unit(n,k,i); S=sym(n,i,j); T=sym(n,j,k)
        assert s.trace(Au*S*T)==1
        g=(bit(k)-bit(i),bit(i)+bit(j),-bit(j)-bit(k))
        assert g in support and sum(g)==0
        basis_count+=1
# U_2 has three uniform labels after restricting its A leg to I,E12,E21.
p_u2=[(0,0,0),(0,2,2),(1,0,1),(1,1,2),(2,1,0),(2,2,1)]
AA=[s.eye(2),unit(2,1,0),unit(2,0,1)]
SS=[sym(2,0,0),sym(2,0,1),sym(2,1,1)]
for i,j,k in p_u2:assert s.trace(AA[i]*SS[j]*SS[k])==1
for leg in range(3):assert sorted(t[leg] for t in p_u2)==[0,0,1,1,2,2]

# Pfaffian inequality, expressed entirely in the same spectral point:
# grade (1,1,1) has A3^2; all six other blocks contain two rank-3 pairings.
assert check_entropy((F(1,5),F(3,5),F(1,5)),[(9,F(2,5)),(2,F(1,15)),(3,F(9,10)),(F(17533,1000),F(-1))])
assert power_gt([(3,F(1)),(2,F(1,12)),(F(3177,1000),F(-1))])
assert F(17533+3177,1000)==F(2071,100)
assert power_gt([(9,F(1)),(2,F(1,6)),(F(101,10),F(-1))])

# Independent exact grade-zero expansion (matrix sizes 4 and 2).
v=s.symbols('v0:16'); t,u,z,e=s.symbols('t u z e')
M=s.Matrix(4,4,v); X=M-s.trace(M)*s.eye(4)/4
Y=s.Matrix([[u,z],[z,-u]])
A=t*X-t**3*e*s.eye(4)/4
B=Y+t**3*e*s.eye(2)
assert s.expand(2*s.trace(A)+s.trace(B))==0
poly=s.Poly(s.expand(2*s.trace(A**3)+s.trace(B**3)),t)
assert poly.monoms()==[(9,),(5,),(3,)]
assert s.expand(poly.coeff_monomial(t**3)-2*s.trace(X**3)-3*e*s.trace(Y**2))==0

for b,alpha,w1,w2,target in [
 (2,F(2071,100),F(177,1000),F(133,1000),F(5455,100)),
 (3,F(2253,100),F(121,500),F(23,250),F(6788,100)),
 (4,F(2763,100),F(269,1000),F(83,1000),F(8140,100)),
]:
    w0=1-2*w1-2*w2
    lo,hi=max(F(0),6*(w1+w2)-2),min(3*w1,6*w2)
    for d in (lo,hi):
        p0,p1,p2,p3=1-3*w1-3*w2+d/2,3*w1-d,3*w2-d/2,d
        assert p0+p1+p2+p3==1 and min(p0,p1,p2,p3)>=0
        factors=[(alpha,p0),(16*b,F(3,4)*p1),(F(103,10),p2),
            (2,F(477,200)*p3),(b,F(3,4)*p3),(target,F(-1))]
        assert check_entropy((w2,w1,w0,w1,w2),factors)
print(f'{basis_count} exact basis contractions; symmetric and mixed full-fiber bounds; '
      'direct-sum degeneration; six strict size 10–12 entropy endpoints verified.')
