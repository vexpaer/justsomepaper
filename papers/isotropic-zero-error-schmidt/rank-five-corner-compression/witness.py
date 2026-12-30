from fractions import Fraction as F
from math import comb
U=F(3173,100)
c=list(map(F,['-4.653','2.021','2.183','2.398','4']))
S=(1/c[1]-1/c[2])*(55-U);C=55/c[1]-S;p=55/C;m=F(5,16)*(121/C+c[0])
assert S==F(3769740,4411843) and C==F(116295260,4411843) and p==F(48530273,23259052) and m==F(-364442089,18607241600)
for v,t in [('0.7476','0.1545'),('0.74765','0.1843'),('0.74767','0.1962')]:
 f=F(v);g=sum(c[j]*comb(4,j)*f**(4-j)*(1-f)**j for j in range(5))
 assert g<0 and m<0 and g/m>F(t)
 print(v, 'mass strictly exceeds', t, 'exact ratio',g/m)
