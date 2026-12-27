"""Exact seven-block certificates for symmetric mixed trace tensors."""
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

def symblock(n):
    if n==3:return [(F(169,50),F(1))]
    if n==4:return [(2,F(477,200))]
    r=n//2
    return [(2,F(1)),(r,F(1,4)),(r*(n-r),F(9,16))]

# At a=5 (split 4+1), first endpoint because only positive K entry 1 starts zero.
P=[F(i,2000) for i in (299,0,924,512,36,217,12)]
assert min(P)==0 and sum(P)==1 and P[1]==0 and K[1]==1
blocks=[symblock(4),[(4,F(3,4))],[(F(103,10),F(1))],[(16,F(3,4))],
        [],symblock(4),[(4,F(3,4))]]
assert power_gt([(4,F(3,2)),(F(103,10),F(1)),(2,-2*F(477,200))])
for i in range(3):
    weights=[F(q) for q in (A*s.Matrix(P))[3*i:3*i+3]]
    assert check_entropy(weights,[(b,x*e) for x,block in zip(P,blocks) for b,e in block]+[(F(1645,100),F(-1))])

# Integer powers, both endpoints throughout the entire uniform marginal fiber.
for n in range(6,32):
    d=n//2;e=n-d; q=n*(n+1)//2
    for u,v in [(d,e),(e,d)]:
        assert power_gt([(27,F(1)),(v*(v+1)//2,F(1)),(v,F(3,2)),
            (q,F(-3))]+[(b,2*x) for b,x in symblock(u)]), n
assert power_gt([(3,F(1)),(2,F(-8,3)),(31,F(7,6)),(29,F(11,12)),(528,F(-1))])
for n in range(308,314):
    d=2*n//3
    assert (d*d*(n-d))**3>n**8
assert 64*(314-1)**6 > 27**3*314**5

# Direct matrix entries verify the rectangular restriction and seven-block
# basis support independently, with varied block sizes and diagonal overlaps.
def unit(n,i,j):
    M=s.zeros(n); M[i,j]=1
    return M
def sym(n,i,j):
    return unit(n,i,j) if i==j else unit(n,i,j)+unit(n,j,i)
count=0
for n in range(2,9):
    for d in range(1,n):
        bit=lambda x: int(x>=d)
        for i,j,k in product(range(n),repeat=3):
            assert (bit(k)-bit(i),bit(i)+bit(j),-bit(j)-bit(k)) in support
            assert s.trace(unit(n,k,i)*sym(n,i,j)*sym(n,j,k))==1
            count+=1
assert count==sum((n-1)*n**3 for n in range(2,9))
print(f"{count} exact contractions; uniform full-fiber endpoints, size five, and both uniform range thresholds verified.")
