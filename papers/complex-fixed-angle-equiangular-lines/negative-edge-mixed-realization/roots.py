import sympy as S
U,t,s=S.symbols('U t s')
V=(U+2)*((U**2-2)*t+4)/((U**2+4*U+2)*t-4);c=((U**2+2*U-2)*t-4)/(2*(U+2))
AB=((t*t+c*c)*(U*U-2*V)-4*t*c*V)/4
kr=S.factor(c*(2-c)/4*(2*(U*U-2*V)+4)/(2*t*(t-2)-2*AB+t*t-c*c))
P=U*t*t-(U*U+2*U+2)*t+4
# k² rational, simplify numerator denominator modulo P
n,d=S.fraction(kr);print('nr',S.factor(S.rem(n,P,t)));print('dr',S.factor(S.rem(d,P,t)))
k0=(s-1)*(s+1)*(2*s*s-s-2)/((2*s*s-1)*(s**3-s-2))
ts=2*(s**3-s-2)/(s*(s*s-2))
p=S.factor(S.together(P.subs(t,ts))).as_numer_denom()[0]
nr=S.factor(S.together((kr-k0).subs(t,ts))).as_numer_denom()[0]
print('p degree',S.Poly(p,U,s).total_degree(),'nr',S.Poly(nr,U,s).total_degree())
r=S.factor(S.resultant(p,nr,U));print('resultant',r)
for f,e in S.factor_list(r)[1]:
 if S.degree(f,s)>0:
  print('factor degree',S.degree(f,s),'count roots s[1,1.2]',S.Poly(f,s).count_roots(S.Rational(1),S.Rational(6,5)), 'intervals',S.polys.polytools.intervals(f,eps=S.Rational(1,10**12)))
f4=2*s**4-7*s**2-2*s+8
f7=2*s**7+4*s**6-3*s**5-12*s**4-10*s**3+6*s**2+12*s+4
expected=2048*s**4*(s-1)**2*(s**2-2)*(s**3-s-2)**6*(2*s**3-3*s-2)**3*f4*f7
assert S.factor(r-expected)==0
assert S.Poly(f4,s).count_roots(1,S.Rational(6,5))==1
assert S.Poly(f7,s).count_roots(1,S.Rational(6,5))==1
for f in [s,s**2-2,s**3-s-2,2*s**3-3*s-2]:
 assert S.Poly(f,s).count_roots(1,S.Rational(6,5))==0
print('exact resultant and Sturm root assertions PASS')
