from fractions import Fraction as F
from math import factorial
x=F(11,6)
for r,b in [(0,F(13,4)),(1,F(17,10))]:
    term=lambda n:x**(2*n)/factorial(2*n+r)
    upper=sum(map(term,range(7)))+term(7)*F(40,39)
    assert x*x/F((16+r)*(15+r))<F(1,40)
    assert upper<b
    print(r,upper, 'margin', b-upper)
assert F(78,25)/F(26,15)==F(9,5)
assert F(22,7)/F(12,7)==F(11,6)
assert F(12,7)**2<3<F(26,15)**2
assert 1-F(17,20)-F(17,5*4096)>F(1,8)
assert 1+F(9,5)**2/2+F(9,5)**4/24>3
assert F(1,8192)/(1-F(1,32768))<F(1,4096)
print("Exact rational estimates passed.")

