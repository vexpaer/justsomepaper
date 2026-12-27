"""Exact certificate arithmetic for the sharp five-factor PPT/SEP ratio."""
from fractions import Fraction as F
from math import comb
from itertools import product
import sympy as S
x,t=S.symbols('x t')
K=list(product(range(2), range(3)))
def L(i,j):
    return S.expand(sum(comb(i,k)*comb(2-i,j-k)*(1+x)**k*(x-1)**(j-k)
                        for k in range(max(0,i+j-2),min(i,j)+1))/comb(2,j))
M=S.Matrix([[(1 if u else (-7 if o else 9))*L(i,j) for u,i in K]for o,j in K])
w=S.Matrix([(1-x)**(2-i)*(1+x)**i for u,i in K])
def nn(poly,lo,hi):
    p,q=S.fraction(S.cancel(poly))
    a,b=(S.Poly(v.subs(x,lo+(hi-lo)*t),t)for v in (p,q))
    def coefs(a):
        if a.is_zero:return [0]
        n=a.degree()
        return [sum(c*S.Rational(comb(j,i),comb(n,i)) for (i,),c in a.terms() if i<=j)
                for j in range(n+1)]
    cb=coefs(b)
    if max(cb)<0:a,b=-a,-b
    assert min(coefs(b))>0 and min(coefs(a))>=0,(poly,lo,hi)
def exact_tail():
    regimes=[
      ([2,5],[1,3],0,S.Rational(1,8),5*x+9),
      ([4,5],[1,3],S.Rational(1,8),S.Rational(1,4),-4*(8*x**3+5*x*x-4*x-2)),
      ([2,4,5],[1,3,5],S.Rational(1,3),S.Rational(1,3),-28*x*x+12*x+9),
    ]
    for C,I,lo,hi,D in regimes:
        H=M[I,C].inv()
        p=(-H*M[I,[0]]).applyfunc(S.cancel)
        ell=(H.T*w[C,0]).applyfunc(S.cancel)
        s=(M[:,C]*p+M[:,0]).applyfunc(S.cancel)
        r=(w-M[I,:].T*ell).applyfunc(S.cancel)
        for v in H:nn(S.denom(S.cancel(v))**2,lo,hi)
        assert list(s[I,0])==[0]*len(I) and list(r[C,0])==[0]*len(C)
        assert S.cancel(r[0]-D)==0
        for f in [*p,*ell,*s,*list(r)[1:]]:nn(f,lo,hi)
        print('Triple-singlet chamber certified:',lo,hi)
def tail_value(b):
    x=F(1,b)
    if b==2:return F(1,32)
    if b==3:return (1-x)**2/(-28*x*x+12*x+9)
    if b<=8:return (1-x)**2/(-4*(8*x**3+5*x*x-4*x-2))
    return (1-x)**2/(5*x+9)
def parity(*dims):
    from math import prod
    return 1/(1+prod(1+F(2,d)for d in dims))
def verify():
    exact_tail()
    target=F(96,89)
    assert tail_value(3)==F(4,89) and tail_value(3)/F(1,24)==target
    # d=2. Embedding gives these lower bounds, including strictness away
    # from the unique nontrivial minimizing dimension profile.
    assert parity(3,2,2,2,2)*32>target
    assert parity(4,3,2,2,2)>F(4,89) and parity(3,3,3,2,2)>F(4,89)
    assert all(tail_value(b)*16/(1-F(1,b))>target for b in (4,5))
    assert tail_value(6)*16>target
    # d=3..6: maximize (1-x)(1+Q) at x=y. The derivative is at
    # least 3*2*(1-4/9)-1>0 on 0<=x<=y<=1/3.
    assert 3*2*(1-F(4,9))-1>0
    for d in range(3,7):
        y=F(1,d)
        cap=F(1,8)*(1-y)**2
        h=parity(d,d,d,d,2)
        assert h/cap>target
        print('d=',d,'ratio floor',h/cap)
    assert 8*parity(7,7,7,7,2)>target
    print('Sharp ratio 96/89, attained only at (3,3,2,2,2) among nonqubit profiles.')
if __name__=='__main__':
    assert __debug__
    verify()
