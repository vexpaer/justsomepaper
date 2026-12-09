"""Exact Bernstein audit of the full paired five-factor PPT chamber atlas."""
from itertools import product
from math import comb
import sympy as S
from itertools import chain
from functools import lru_cache
z,x,y,t,u=S.symbols('z x y t u')
K=list(product(range(2),range(3),range(3)))
def L(a,i,j):
    return S.expand(sum(comb(i,h)*comb(2-i,j-h)*(1+a)**h*(a-1)**(j-h)
                        for h in range(max(0,i+j-2),min(i,j)+1))/comb(2,j))
M=S.Matrix([[(1 if not h else z+2*s-1)*L(x,i,j)*L(y,k,l)
                 for s,i,k in K] for h,j,l in K])
W=S.Matrix([(1+z*(2*s-1))*(1-x)**(2-i)*(1+x)**i*(1-y)**(2-k)*(1+y)**k
             for s,i,k in K])
N=x**2*(1+y**2)+2*x*y**2
E=1+2*x+y**2
mid=[11,13,14,15,16,17]
high=[13,14,15,16,17]
J=[1,3,5,9,11]
def matinv(A):
    from sympy.polys.matrices import DomainMatrix
    num,den=DomainMatrix.from_Matrix(A).inv_den(method='rref')
    return num.to_Matrix()/num.domain.to_sympy(den)
def cancel(a):return S.cancel(a)
@lru_cache(None)
def basis(cols,rows):
    cols,rows=list(cols),list(rows)
    A=M[rows,cols]
    H=matinv(A).applyfunc(cancel)
    assert (A*H).applyfunc(cancel)==S.eye(len(cols))
    # H is defined at every strictly positive physical reciprocal dimension.
    for v in H:
        coeff=S.Poly(S.denom(v),x,y,z).coeffs()
        assert coeff and (min(coeff)>0 or max(coeff)<0)
    p=(-H*M[rows,[0]]).applyfunc(cancel)
    dual=(H.T*W[cols,0]).applyfunc(cancel)
    slack=(M[:,cols]*p+M[:,0]).applyfunc(cancel)
    rem=(W-M[rows,:].T*dual).applyfunc(cancel)
    assert all(slack[i]==0 for i in rows)
    assert all(rem[i]==0 for i in cols)
    assert cancel((W[cols,0].T*p)[0]+W[0]-rem[0])==0
    return p,dual,slack,rem


# Row/column chart data is in atlas.py, also used by the independent Fraction evaluator.
from atlas import charts, geometry, partition

def bernstein(f,strict=False):
    p=S.Poly(f,t,u)
    if p.is_zero:return not strict
    a,b=p.degree_list()
    terms=p.terms()
    for i,j in product(range(a+1),range(b+1)):
        c=sum(v*S.Rational(comb(i,k),comb(a,k))*S.Rational(comb(j,l),comb(b,l))
              for (k,l),v in terms if i>=k and j>=l)
        if c<0 or (strict and c==0):return False
    return True

def on_square(f,x0,y0):
    n,d=map(lambda p:S.expand(p.subs(x,x0).subs(y,y0)),S.fraction(cancel(f)))
    if bernstein(-d,True):n,d=-n,-d
    if not bernstein(d,True):return False
    p=S.Poly(n,t,u)
    if p.is_zero:return True
    i=min(i for (i,j),c in p.terms());j=min(j for (i,j),c in p.terms())
    return bernstein(S.expand(n/t**i/u**j))

def endpoint(v,e,map_x,map_y,sign,gate):
    f=cancel(v.subs(z,e))
    if on_square(f,map_x,map_y):return True
    if not sign:return False
    n,d=S.fraction(f)
    # This secondary route proves the inequality only on the chosen gate side.
    if S.rem(n,gate,x)!=0:return False
    return on_square(sign*cancel(n/(gate*d)),map_x,map_y)

def verify():
    geo=geometry(x,y)
    grids=((t*y,u/3),(t*y*y,u/3),(y*y+t*(y/2-y*y),u/4),(y/2+t*y/2,u/5))
    assert len(charts)==18 and len(grids)==4
    end=partition(*geo)
    total=0
    for label,grid,gate_sign,lo_key,hi_key,C,I in charts:
        lo,hi=end[lo_key],end[hi_key]
        gate=geo[-1]
        p,k,s,r=basis(tuple(C),tuple(I))
        def affine(v):
            return cancel(v*(1+z)) if S.degree(S.denom(v),z)>0 else v
        tests=list(chain(p.applyfunc(affine),s.applyfunc(affine),k,list(r)[1:]))+[cancel(hi-lo)]
        for idx,v in enumerate(tests):
            n,d=S.fraction(v)
            assert S.degree(n,z)<=1 and S.degree(d,z)<=0
            for e in [lo,hi]:
                assert endpoint(v,e,*grids[grid],gate_sign,gate),(label,idx,S.factor(v.subs(z,e)))
        print(label,'proved',len(tests)*2,'endpoint sign inequalities',flush=True)
        total+=len(tests)*2
    print('Verified',len(charts),'charts;',total,'exact endpoint inequalities.')
if __name__=='__main__':
    assert __debug__
    verify()
