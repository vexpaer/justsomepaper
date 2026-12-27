from fractions import Fraction as F
from itertools import combinations

MULT = (2,1,1,1,2,2)
rho = tuple(F(a,51381) for a in (245,5,1341,245,24505,145))
assert sum(m*x for m,x in zip(MULT,rho)) == 1
def icon(z): return tuple(map(F,z))
def mat(a):return tuple(tuple(map(F,row)) for row in a)
def diag_block(z):
    c,d,a,b,u,v=map(F,z);e=(b-a)/2;f=(v-u)/2
    return ((c,e,f),(e,c,f),(f,f,d)),(a+b,u+v)
def tr(z):return sum(m*x for m,x in zip(MULT,z))
def det(a):
    if not a:return F(1)
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in a[1:]]) for i,x in enumerate(a[0]))
def psd(a):
    return all(det([[a[i][j] for j in ix] for i in ix])>=0
               for m in range(1,len(a)+1) for ix in combinations(range(len(a)),m))
def lograw(z):
    # 1 <= z <= 2: 2 atanh((z-1)/(z+1)), convergent rational series.
    assert 1<=z<=2
    t=(z-1)/(z+1);m=24
    lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(m))
    hi=lo+2*t**(2*m+1)/((2*m+1)*(1-t*t))
    return lo,hi
def log(z):
    assert z>0
    p=0
    while z<1:z*=2;p-=1
    while z>2:z/=2;p+=1
    l,h=lograw(z);a,b=lograw(F(2))
    return (l+p*a,h+p*b) if p>=0 else (l+p*b,h+p*a)
def avglog(z):
    p=[log(v) for v in z]
    return tuple(sum(m*r*v[j] for m,r,v in zip(MULT,rho,p)) for j in range(2))
def aval(z):
    assert min(z)>0
    return avglog(z)
def primal(aa,bb,eps,scale):
    x=tuple(F(t,scale) for t in aa);y=tuple(F(t,scale) for t in bb)
    assert min(x)>0 and min(y)>=0
    assert all(t>=eps*u for t,u in zip(y,x))
    for sg in [1,-1]:
        core,w=diag_block(tuple(t+sg*u for t,u in zip(y,x)))
        assert psd(core) and min(w)>=0
    return avglog(tuple(t*tr(y)/u for t,u in zip(rho,x)))
def identity(n):
    return mat(([int(i==j) for j in range(n)] for i in range(n)))
def lin(a,b,aa=1,bb=1):
    return tuple(tuple(aa*x+bb*y for x,y in zip(r,s)) for r,s in zip(a,b))
def mm(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,s)) for s in zip(*b)) for r in a)
def pt_data(core,l,h):
    # Eigenvalues of the partial transpose of a diagonal sector core
    # plus the two swap-invariant classes of off-diagonal scalars.
    return (core[0][0],core[2][2],l-core[0][1],l+core[0][1],
            h-core[0][2],h+core[0][2])
I3=identity(3)
w=icon((5,5,7)); W=tuple(tuple(a*b/99 for b in w) for a in w)
K=lin(I3,W,1,-2) # sign of the partial transpose, diagonal sector
g=pt_data(K,F(1),F(1))
tau=tuple(F(t,519) for t in (5,5,9,5,145,5))
assert rho==tuple(a*b for a,b in zip(g,tau))
# In the diagonal sector the PT of the unnormalised input is
# 1/20 I minus the weighted adjacency matrix, with eigenvalues
# 1/20 - 1, 1/20 + 49/50, 1/20 + 1/50.
assert tr(tau)+2*F(95,519)==1
assert min(g)>0 and max(g)<=2
assert aval(g)[1]<F(504,1000)
# Kappa-support lower bound via T sign(Tau^Gamma) T.
eta=F(1,50)
Kedge=mat(((0,F(-1,2),0),(F(-1,2),0,0),(0,0,0)))
T=lin(I3,Kedge,1-eta**2,-eta/2)
T_l=1-eta**2-eta/4
T_h=1-eta**2
g2=pt_data(mm(mm(T,K),T),T_l*T_l,T_h*T_h)
assert aval(g2)[0]>F(504,1000)
assert primal((286,301,510,286,2495,318),(800,1990,0,800,1574,1250),0,10000)[1]<F(565,1000)
# Bell-rank two dual.
A=mat(tuple(tuple(F(t,10000) for t in row) for row in
            ((5435,3686,-4777),(3686,5435,-4777),(-4777,-4777,5006))))
B=mat(tuple(tuple(F(t,10000) for t in row) for row in
            ((4569,4567,4777),(4567,4569,4777),(4777,4777,4998))))
assert psd(A) and psd(B)
Cvec=icon((0,0,F(8253,5000),0,0,0))
As=F(1747,10000)
drive=tuple(x+y for x,y in zip(pt_data(lin(A,B),As,F(1)),Cvec))
den=F(501,500)
assert max(drive)<=den
drive2=tuple((x+y/2)/den for x,y in zip(pt_data(lin(A,B,1,-1),As,F(1)),Cvec))
assert aval(drive2)[0]>F(586,1000)
assert primal((55,129,24,55,244,63),(68,174,12,68,222,87),F(1,2),1000)[1]<F(597,1000)
# Ordinary PPT lower bound.
u=F(26,25)
v=F(999,1000)/(u*u)
gp=icon((1-v,1-v*u*u,1+v,1-v,1+v*u,1-v*u))
assert aval(gp)[0]>F(603,1000)
print('Exact certificates: R < 0.504 < K < 0.565 < 0.586 < F_2 < 0.597 < 0.603 < E_PPT.')
d0=F(1151,3725)
assert d0+F(1,25)-2*(1-d0)*F(25,99)==0
assert d0+F(7,5)-2*(1-d0)*F(35,99)>0
print('Boundary example: positive input and reference, nonsingular partial transpose, one-dimensional binegativity kernel.')
fast=F(2,5)
edge12=fast+F(1,25)
edge13=fast+F(7,5)
r12=edge12/(edge12-2*(1-fast)*F(25,99))
r13=edge13/(edge13-2*(1-fast)*F(35,99))
assert 1<r13<3<r12<4
print('Positive-binegativity example: exact minimum Bell Schmidt rank for stabilization is 4.')

sim = tuple(F(z, 1225) for z in (24,51,50,98,300,90))
z = icon((7,7,-10))
corr,other = diag_block(sim)
assert all(corr[i][j] == (-w[i]*w[j]+z[i]*z[j])/1225 for i in range(3) for j in range(3))
assert sum(a*b for a,b in zip(w,z))==0 and min(other)>0
assert tr(sim)+F(198,1225)==1
assert sim[2]-F(2*25,1225)==0 and sim[4]-F(2*35,1225)>0
assert tr(tuple(a*b for a,b in zip(sim,g)))==1
print('Simultaneous-singularity example: partial transpose and binegativity each have a kernel; the input is faithful.')
