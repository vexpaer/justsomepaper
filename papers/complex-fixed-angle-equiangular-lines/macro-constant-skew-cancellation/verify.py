import sympy as S
s,q=S.symbols('s q',positive=True)
t=2*(s**3-s-2)/(s*(s*s-2));c=t*(1-s**-2);a=t/(2*s);ysq=S.Integer(0)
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
print('P',P,'M',M,'gap',gap)
print('gap factor',S.factor_list(gap.as_numer_denom()[0]))
F14=[f for f,e in S.factor_list(gap.as_numer_denom()[0])[1] if S.degree(f,s)==14][0]
print('gap roots',S.Poly(F14,s).count_roots(1,S.Rational(129,100)),S.Poly(F14,s).intervals(eps=S.Rational(1,10**12)))
print('Pdet/pp',S.factor(pdet/pp),'Mdet/mm',S.factor(mdet/mm))
def ck(f,L,U,roots=0,sgn=1):
 n,d=S.factor(f).as_numer_denom();nr=S.Poly(n,s).count_roots(L,U);dr=S.Poly(d,s).count_roots(L,U);sign=S.sign(f.subs(s,L));print('check',nr,dr,sign);assert nr==roots and dr==0 and sign==sgn
for f in [pp.coeff(q),mm.coeff(q)]:
 ck(f,1,S.Rational(129,100),sgn=-1)
ck(M,1,S.Rational(129,100))
ck(gap,1,S.Rational(129,100),1)
Q=S.factor((P+M)/2)
for f in [Q,p11.subs(q,Q),m11.subs(q,Q),mdet2.subs(q,Q)]:
 ck(f,1,S.Rational('1.23'))
lo=S.Rational('1.2178925159');hi=S.Rational('1.2178925160')
assert S.Poly(F14,s).count_roots(lo,hi)==1
assert gap.subs(s,lo)>0>gap.subs(s,hi)
print('root isolating interval',lo,hi,'t bracket',S.N(t.subs(s,lo),15),S.N(t.subs(s,hi),15))
dp=S.factor(pdet/pp*(q+al*be));dm=S.factor(mdet/mm*(q+al*be))
assert not dp.has(q) and not dm.has(q)
ck(dp,1,S.Rational('1.29'),sgn=1);ck(dm,1,S.Rational('1.29'),sgn=-1)
assert S.factor(S.diff(t,s))==S.factor(-4*(s-1)*(s*s-2*s-2)/(s*s*(s*s-2)**2))
print('exact sharp real-core threshold PASS')
