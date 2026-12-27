"""Exact primal/dual proof of two PPT chambers (dimensions D,b,b,d,d)."""
from itertools import product
from math import comb
import sympy as S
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
def basis(cols,rows):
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

def coeffs_nonnegative(f):
    P=S.Poly(f,t,u)
    if P.is_zero:return True
    a,b=P.degree_list()
    terms=P.terms()
    for i,j in product(range(a+1),range(b+1)):
        s=sum(c*S.Rational(comb(i,k),comb(a,k))*S.Rational(comb(j,l),comb(b,l))
              for (k,l),c in terms if i>=k and j>=l)
        if s<0:return False
    return True

def mapped(f):
    return S.expand(f.subs(x,t*y*y).subs(y,u/3))

def endpoint_nonnegative(raw,z0):
    f=cancel(raw.subs(z,z0))
    p,q=S.fraction(f)
    a,b=mapped(p),mapped(q)
    if coeffs_nonnegative(-b): a,b=-a,-b
    # Positive constant plus nonnegative monomial terms in all denominators.
    if not (b.subs({t:0,u:0})>0 and all(c>=0 for c in S.Poly(b,t,u).coeffs())):
        print('den',S.factor(b));return False
    # Remove only manifestly nonnegative boundary factors; avoids raising degrees.
    a=S.Poly(a,t,u)
    if a.is_zero:return True
    i=min(i for (i,j),c in a.terms());j=min(j for (i,j),c in a.terms())
    a=S.expand(a.as_expr()/t**i/u**j)
    return coeffs_nonnegative(a)

def expected():
    P=x**2*y**2
    Q=(1+2*x)**2*(1+2*y)**2
    G=(1-x)**2*(1-y)**2*(Q+1-2*z)
    b=[P,x*x*y,x*y*y,N/E]
    a=[16*P, 8*x*x*(1-2*y)*(1+y), 8*x*(1+x)*(2*y-2*y*y-x), 4*x*x*E]
    return b,a,[G+sum(c*(z-r) for c,r in zip(a[:j],b[:j]))
                for j in range(5)]

def verify():
    # x = t y², 0 ≤ t,u ≤ 1, y=u/3; positive physical y,x.
    b,a,target=expected()
    ends=[0,*b,x]
    for f in [ends[i+1]-ends[i] for i in range(5)]+a:
        assert endpoint_nonnegative(f,0)
    I1=[1,3,5,7,9,11,13,15,17]
    colsets=[list(range(9,18)),list(range(10,18)),list(range(11,18)),mid,high]
    rowsets=[I1,I1[:-1],I1[:-2],sorted(J+[7]),J]
    for j,(cols,rows,lo,hi) in enumerate(zip(colsets,rowsets,ends,ends[1:])):
        print('Start chamber',j+1,flush=True)
        p,d,s,r=basis(cols,rows)
        # Cancel the 1+z denominator only where it is present.
        def affine(v):
            return cancel(v*(1+z)) if S.degree(S.denom(v),z)>0 else v
        values=[('p',i,affine(v)) for i,v in zip(cols,p)]
        values += [('s',i,affine(v)) for i,v in enumerate(s)]
        values += [('d',i,v) for i,v in zip(rows,d)]
        values += [('r',i,v) for i,v in enumerate(r) if i]
        errors=[]
        for name,i,v in values:
            num,den=S.fraction(v)
            if S.degree(den,z)>0 or S.degree(num,z)>1:
                print('not affine',name,i,v);errors.append((name,i,'affine'));continue
            for e in [lo,hi]:
                if not endpoint_nonnegative(v,e):
                    print('failed',name,i,e,S.factor(v));errors.append((name,i,e))
        assert not errors, errors
        print('Exact sign audit:', cols, len(values), 'entries, two endpoints each',flush=True)
        assert S.cancel(r[0]-target[j])==0
        print('Verified hinge formula for chamber',j+1,flush=True)
    return True
if __name__=='__main__':
    assert __debug__
    verify()
