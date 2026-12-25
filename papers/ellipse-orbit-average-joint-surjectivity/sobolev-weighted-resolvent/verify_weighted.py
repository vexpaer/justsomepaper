from fractions import Fraction as F
k=F(1,1000); h=F(1,2000)
qmin=F('0.997'); cmax=1+6*k*k
# squared comparisons give rigorous rational checks for half-integer exponents.
assert F('6')+8*k+12*k*k<F('6.009')
assert 4+2*F('6.009')*k<F('4.013')
assert (cmax*F('4.013')/2)**2 < F('2.02')**2*qmin**3
assert F('2.02')/(1-F('1.012')*k)**3 < F('2.03')
u2=F('4.04')*F('1.002')**2 + F('2.024')*F('2.03')*k
assert u2 < F('4.062')
w2=F('4.062')*(1+F('1.00407')**2)/(1-F('2.03')*k)
assert w2<F('8.18')
g2=F('4.062')*(1+F('1.00407')**2)+F('2.03')*F('8.18')*k
assert g2<F('8.2')
assert 505+F(16,2)/(1-4*k)<514
assert 320+F('3.55')**2/(2*(1-F('3.55')*k))<327
assert F('3.464')**2<12 # lower bound for 2 sqrt(3)
assert F('3.464')-F(1682,2000)>2
assert F('3.464')-F(3037)*h>F('1.94')
# exp(-x) <= 1-x+x^2/2, x>=0
assert F('0.97')-F('0.97')**2*h/2>F('0.9')
assert 1-k/2>F('0.9')
# explicit off-diagonal H^1
assert (F('8.2')*(1+4*h)**2)**2 < F('8.3')**2*(1-F('3.55')*h)**5
assert F('0.9')-F('8.3')/20>F(12,25)
# Ordinary H^1 transfer estimates for T and inverse.
assert 1-F('2.03')*h>F('.998') and 1/(1+F('2.03')*h)>F('.998')
assert F('4.062')/(1-F('2.03')*h)**3<F('4.1')
assert 1 < F('1.004')**2*F('.998')**3
assert (F('4.1')*h)**2 < F('.003')**2*F('.998')**5
assert F('1.004')+F('.003')<F('1.01')
# Distributional H^-1 right inverse combined quantitative constant.
assert (2*F(25,12)*F('4.0401'))**2*F(3200,3)<599**2
# Symbolic first-order identity coefficient of c = cos(2x) for all j:
# H0= -sqrt3*(1+c), G0'=-2sqrt3*c => -2(j+1)+2j*c,
# equal to -2[1+j(1-c)]. Check numerous orders exactly.
for j in range(101):
    assert (-(2*j+2),-(2*j+2)+2*(2*j+1)) == (-2*(1+j),2*j)
print('PASS: 22 rational inequalities, 101 integer-order coefficient checks.')
print('This is an arithmetic replay of analytic estimates, not an operator truncation.')

