from fractions import Fraction as F
from math import comb
c=list(map(F,['-4.653','2.021','2.183','2.398','4']))
d=-c[0];l2=1/c[1]-1/c[2]
assert (1/c[1]-1/c[3]-l2)/l2 == F(434515,388476)
assert (1/c[1]-1/c[4]-l2)/l2 == F(3672157,648000)
S=l2*(55-F(320001,10000));C=55/c[1]-S;p=55/C;m=F(5,16)*(121/C-d)
assert S==F(18629919,22059215) and C==F(581695081,22059215)
assert p==F(110296075,52881371) and m==F(-3405654263,169220387200)
for f,w in [('0.7476','0.1504'),('0.74765','0.1793'),('0.74767','0.1909')]:
 x=F(f);g=sum(c[j]*comb(4,j)*x**(4-j)*(1-x)**j for j in range(5));assert g/m>F(w)
 print(f, 'mass >', w)
print('PASS exact witness consequences')
