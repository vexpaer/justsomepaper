import sympy as S
s,q=S.symbols('s q',positive=True)
t=2*(s**3-s-2)/(s*(s*s-2));c=t*(1-s**-2);a=t/(2*s);ysq=S.factor(a*(2-a))
al=S.factor((t+c)/2);be=S.factor((2*t-c)/(2*(s*s+1)))
kap2=(s-1)*(s+1)*(2*s*s-s-2)/((2*s*s-1)*(s**3-s-2))
# D S /2 coefficients, u,w,z basis; off odd contains g (sqrt q).
K=S.factor((1-kap2)*al*be/(al*be+q))
d11=S.factor(t*t/2+2*K*be**2*s**4)
d12=S.factor(2*K*s**2*(be**2+q))
d13=S.factor(-4*K*s**2*be) # times sqrt(q)
d22=S.factor(2*K*(al**2+be**2+2*q))
d23=S.factor(-4*K*(be-al)) # times sqrt(q)
d33=S.factor(4*K*(q-al*be))
# plus = A-D S/2, on u-w,z. minus = A+D S/2 full.
p11=S.factor(4*t-2*c+8*a-d11-d22+2*d12)
p22=S.factor(2*(t+c)-d33)
p12sq=S.factor(q*(d13-d23)**2+16*ysq*(1+1/s)**2)
pdet=S.factor(p11*p22-p12sq)
m11=S.factor(2*t+d11);m22=S.factor(2*(t-c)+d22);m33=S.factor(2*(t+c)+d33)
m12=S.factor(-4*a+d12)
m13sq=S.factor(q*d13*d13+16*ysq)
m23sq=S.factor(q*d23*d23+16*ysq/s**2)
mprod=S.factor(q*d13*d23-16*ysq/s)
mdet2=S.factor(m11*m22-m12*m12)
mdet=S.factor(m11*m22*m33-m11*m23sq-m22*m13sq-m33*m12*m12+2*m12*mprod)
# Exact polynomial reduction: the two determinants have positive common denominator
# and opposite-signed prefactors. Strip only the unique linear-in-q factor.
pp=[f for f,e in S.factor_list(pdet.as_numer_denom()[0])[1] if f.has(q)][0]
mm=[f for f,e in S.factor_list(mdet.as_numer_denom()[0])[1] if f.has(q)][0]
assert S.degree(pp,q)==S.degree(mm,q)==1
P=S.factor(-pp.subs(q,0)/pp.coeff(q)); M=S.factor(-mm.subs(q,0)/mm.coeff(q))
gap=S.factor(P-M)
z0=[f for f,e in S.factor_list(gap.as_numer_denom()[0])[1] if S.degree(f,s)==24][0]
lo=S.Rational(12095736232,10**10);hi=lo+S.Rational(1,10**10)
b=S.Rational(129,100)
endpoint=(1+S.sqrt(17))/4
assert lo<hi<endpoint<b<S.sqrt(2)
assert S.Poly(z0,s).count_roots(lo,hi)==1
assert z0.subs(s,lo)<0<z0.subs(s,hi)
def check(f,L,U,roots=0,sgn=1):
    n,d=S.factor(f).as_numer_denom()
    assert S.Poly(n,s).count_roots(L,U)==roots
    assert S.Poly(d,s).count_roots(L,U)==0
    assert S.sign(f.subs(s,L))==sgn
    print('degrees',S.degree(n,s),S.degree(d,s),'roots',roots,'sign',sgn)
for f in [pp.coeff(q),mm.coeff(q),M]:check(f,1,b)
check(gap,1,b,1)
assert gap.subs(s,hi)<0
Q=S.factor((P+M)/2)
for f in [Q,p11.subs(q,Q),m11.subs(q,Q),mdet2.subs(q,Q)]:check(f,1,S.Rational(121,100))
# check ratio of determinant / its linear factor is of the claimed sign.
# Common denominator q*positive+constant = s^6(s^2-2)^2*(q+alpha beta).
pd=S.factor(pdet/pp);md=S.factor(mdet/mm)
assert S.factor(pd*(q+al*be))==S.factor(8*(s**3-s-2)/(s**12*(s**2-2)**6))
# sign of minus prefactor positive while s^2-s-1<0.
assert S.factor(md*(q+al*be))==S.factor(-64*(s**2-s-1)*(s**3-s-2)**2/(s**14*(s**2-2)**8))
assert S.factor(t-4)==S.factor(-2*(s-1)**2*(s+2)/(s*(s*s-2)))
assert S.factor(S.diff(t,s))==S.factor(-4*(s-1)*(s*s-2*s-2)/(s*s*(s*s-2)**2))
assert S.Rational(44341094789,10**10)<t.subs(s,lo)<t.subs(s,hi)<S.Rational(44341094796,10**10)
print('threshold polynomial:',z0)
print('isolated s',lo,hi,'t lies in (4.4341094789,4.4341094796)')
# Independent algebraic local classification, u!=v.
u,v,U,V,T,C=S.symbols('u v U V T C')
aa=(T*u-C*v)/2;bb=(T*v-C*u)/2
def sym_uv(expr):
    x=S.symmetrize(S.cancel(expr),[u,v],formal=True)
    assert x[1]==0
    return x[0].subs({x[2][0][0]:U,x[2][1][0]:V})
cc=T*(U*U-2*V-2)/(2*V)
f=sym_uv((u*u*aa*(2-aa)-v*v*bb*(2-bb))/(u-v)).subs(C,cc)
assert S.factor(f-T*(U*U-U*T+2)/2)==0
g=sym_uv(4*(aa*(2-aa)+bb*(2-bb))-(u*u+v*v)*C*(2-C)).subs(C,cc).subs(T,U+2/U)
assert S.factor(g+(U*U+2)*(U*U-2*V)*(U**3-U*U*V+2*U*U-2*U*V-2*U-2*V-4)/(U*U*V))==0
VV=(U+2)*(U*U-2)/(U*U+2*U+2)
assert S.factor(cc.subs(T,U+2/U).subs(V,VV)-(U**4-4)/(2*U*(U+2)))==0
assert S.factor(4*a*(2-a)-s*s*c*(2-c))==0
print('local classification identities PASS')
