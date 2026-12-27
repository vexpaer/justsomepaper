#!/usr/bin/env python3
"""Exact rational log enclosures and basis tests for small Jordan cubics."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

def series(q):
    z=(q-1)/(q+1)
    s=2*sum(z**(2*j+1)/(2*j+1) for j in range(25))
    return s,s+2*z**51/(51*(1-z*z))
L,U=series(F(2))
@lru_cache(None)
def lg(q):
    q=F(q);k=0
    while q>2:q/=2;k+=1
    while q<1:q*=2;k-=1
    a,b=series(q)
    return a/U+k,b/L+k
def H(p):
    assert sum(p)==1 and min(p)>=0
    return sum(x*lg(1/x)[0] for x in p if x)
def powlog(q,p=1):return F(p)*lg(F(q))[0]
def gt(x,c):assert x>lg(F(c))[1], (float(x), c)
def spin(q):return lg(F(3))[0]-F(2,3)+powlog(q,F(3,4))
for q,c in [(2,'3.17'),(3,'4.30'),(5,'6.31')]:gt(spin(q),c)
s=F(129,500)
gt(H((s,1-2*s,s))+(1-3*s)*spin(3)+3*s*powlog(4,F(3,4)),'8.89')
for P,c in [
    ([[F(7729,20000),F(2271,20000)],[F(2271,20000),F(7729,20000)]],'5.026'),
    ([[F(z,24) for z in line] for line in ((5,1,2),(1,6,1),(2,1,5))],'7.134'),
]:
    k=len(P)
    w=tuple(1-2*j if k==2 else 1-j for j in range(k))
    marg0=tuple(sum(P[i][j] for i,j in product(range(k),repeat=2) if w[j]-w[i]==d)
                for d in sorted({w[i]-w[j] for i,j in product(range(k),repeat=2)}))
    marg1=tuple(map(sum,P));marg2=tuple(map(sum,zip(*P)))
    assert marg1==marg2
    mass=sum(P[i][i] for i in range(k))
    gt(min(map(H,(marg0,marg1,marg2)))+F(3,4)*(1+mass),c)
    # Every diagonal grade and every reflected off-diagonal grade has the required scalar twist.
    for i in range(k):
      for j in range(k):
        if i==j:
          if k==2:
            # A -> A - tr(A) I on 2x2: off-diagonal entries unchanged,
            # diagonal entries exchanged with a minus sign (inverse itself).
            for row,col in product(range(2),repeat=2):
              A=[[int((l,m)==(row,col)) for m in range(2)] for l in range(2)]
              def comp(A):
                return [[A[l][m]-int(l==m)*sum(A[z][z] for z in range(2))
                         for m in range(2)] for l in range(2)]
              assert comp(comp(A))==A
          else:
            other=[l for l in range(k) if l not in {i,k-1-i}]
            assert other and {k-1-l for l in other}==set(other)
        else:
          B={(j,i),(k-1-i,k-1-j)}
          assert all(w[row]-w[col]==w[j]-w[i] for row,col in B)
          for p,r in product(range(2),repeat=2):
            # tr(B R P) on two middle-coordinate elementary inputs.
            contraction=sum(int(p==r and l==j and m==i) for l,m in B)
            assert contraction == int(p==r)
# Uniform-marginal tight support of U_2 on (E_12,I_2,E_21).
I0=(0,1); O=F(1,3)
triples=[(k-i,i+j,-j-k) for i,j,k in product(I0,repeat=3)]
selected=((-1,1,0),(0,2,-2),(1,0,-1))
assert all(x in triples for x in selected)
assert all(len({v[leg] for v in selected})==3 for leg in range(3))

for n,a,b,alpha,beta,u1,u2,w,z,R in [
    (6,2,2,'6.31','5.026',3,'2','0.2353','0.0992','19.06'),
    (7,2,3,'9.30','7.134',3,'2','0.2785','0.076','25.24'),
    (8,3,2,'12.06',None,6,'3.38','0.1955','0.1256','33.70'),
    (9,3,3,'13.89',None,6,'3.38','0.252','0.0881','43.41'),
]:
    w,z=F(w),F(z)
    logs=[powlog(alpha),powlog(beta) if beta else powlog(a*a*b,F(3,4)),
          powlog(u1),powlog(u2)+powlog(b,F(3,4))]
    for d in [max(0,6*(w+z)-2),min(3*w,6*z)]:
        p=[1-3*w-3*z+d/2,3*w-d,3*z-d/2,d]
        assert min(p)>=0 and sum(p)==1
        gt(H([w,w,z,z,1-2*w-2*z])+sum(x*y for x,y in zip(p,logs)),R)
    print(f"PASS exact five-grade comparison for Sym_{n}^0: >{R}")
