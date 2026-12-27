"""Symbolic proof of the PPT support formulas (requires SymPy, no LP solver)."""
if not __debug__:
    raise RuntimeError("Run with assertion checking enabled (no -O).")
from itertools import product
from sympy import Matrix, Poly, S, cancel, degree, fraction, prod, symbols

a, b, c = symbols("a b c")
w, p, q = symbols("w p q")
signs = list(product((1, -1), repeat=3))
sectors = list(product((0, 1), repeat=3))
M = Matrix([[prod(s if e else d-s for s, e, d in zip(col, row, (a, b, c)))
             for col in signs] for row in sectors])
target = Matrix([0]*7+[1])
sep = (b-1)/(4*b)

def witnesses(M, I, J):
    """Primal and dual vectors from a pinned square basis."""
    E = M.extract(J, I).col_join(Matrix.ones(1, len(I)))
    r = Matrix([0]*len(J)+[1])
    cand = E.inv()*r
    Y = E.T.inv()*Matrix([int(j==7) for j in I])
    x = Matrix([cand[I.index(j)] if j in I else 0 for j in range(8)]).applyfunc(cancel)
    y = Matrix([-Y[J.index(j)] if j in J else 0 for j in range(8)]).applyfunc(cancel)
    value = cancel(Y[-1])
    assert cancel(value-x[7])==0
    assert cancel(sum(x)-1)==0
    slack = (Matrix.ones(8,1)*value-M.T*y-target).applyfunc(cancel)
    return value, [*x, *y, *(M*x).applyfunc(cancel), *slack]

def nonnegative(expr, a_sub, bc_sub, first, strict=False):
    """Shift sorted dimension variables to nonnegative free variables."""
    expr=cancel(expr)
    if expr==0:
        assert not strict
        return
    n,d=fraction(expr)
    polys=[]
    for f in (n,d):
        # Clear the positive denominator in the chart for a in [b,bc).
        k=int(degree(f,a)) if first else 0
        g=cancel(f.subs(a,a_sub)*(1+w)**k).subs(bc_sub,simultaneous=True)
        polys.append(Poly(g,w,p,q))
    n,d=polys
    if d.TC()<0:
        n,d=-n,-d
    assert d.TC()>0 and min(d.coeffs())>=0,(expr,'denominator')
    assert min(n.coeffs())>=0,(expr,'numerator')
    if strict:
        assert n.TC()>0,(expr,'strictly positive constant term')

charts=(
    ((0,1,2,7),(1,2,4), b*(1+c*w)/(1+w),
        ({b:4+p,c:S(2)},{b:3+p+q,c:3+q}), True),
    ((0,1,2,3,7),(1,2,4,7), b*c+w,
        ({b:2+p+q,c:2+q},), False),
)
# Expanded first denominator from the analytic formula.
D0=a*b*b*c*c-a*b*b+a*b*c-a*b-a*c*c-a*c-b*b*c*c+b*b*c+b*c*c+b*c
D1=a*(b*c+b+c+2)-b*c
expected=(b*c*(a-1)*(b-1)*(c-1)/(2*D0), b*c*(a-1)/(2*D1))
for k,(I,J,a_sub,bc_subs,first) in enumerate(charts):
    value, rays=witnesses(M,I,J)
    assert cancel(value-expected[k])==0
    for bc_sub in bc_subs:
        for v in rays:
            nonnegative(v,a_sub,bc_sub,first)
        nonnegative(value-sep,a_sub,bc_sub,first,strict=True)

exceptions={
    (2,2,2):S(1)/8, (3,2,2):S(3)/20, (3,3,2):S(4)/23,
    (4,3,2):S(18)/95, (5,3,2):S(120)/599,
}
for dims,goal in exceptions.items():
    spec=dict(zip((a,b,c),dims))
    value,rays=witnesses(M.subs(spec),(0,1,2,4,7),(1,2,4,7))
    assert value==goal and all(x>=0 for x in rays)
    assert (value==sep.subs(spec))==(dims==(2,2,2))
print('Exact symbolic PPT optimization: both uniform charts and five finite exceptions verified')
