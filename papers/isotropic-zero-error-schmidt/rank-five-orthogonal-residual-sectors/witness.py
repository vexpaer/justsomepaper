from fractions import Fraction as F
from math import comb
U=F(2930,100)
c=list(map(F,['-4.653','2.021','2.183','2.398','4']))
S=(1/c[1]-1/c[2])*(55-U);C=55/c[1]-S;p=55/C;m=F(5,16)*(121/C+c[0])
assert (S,C,p,m)==(F(4163400,4411843),F(115901600,4411843),F(48530273,23180320),F(-27285709,1854425600))
for v,t in [('0.7476','0.2057'),('0.74765','0.2453'),('0.74767','0.2612')]:
 f=F(v);g=sum(c[j]*comb(4,j)*f**(4-j)*(1-f)**j for j in range(5))
 assert g<0 and m<0 and g/m>F(t)
 print(v,'mass strictly exceeds',t,'exact ratio',g/m)
