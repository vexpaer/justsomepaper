from fractions import Fraction as F
from math import comb
U=F(3018,100)
c=list(map(F,['-4.653','2.021','2.183','2.398','4']))
S=(1/c[1]-1/c[2])*(55-U);C=55/c[1]-S;p=55/C;m=F(5,16)*(121/C+c[0])
assert (S,C,p,m)==(F(4020840,4411843),F(116044160,4411843),F(48530273,23208832),F(-153011837,9283532800))
for v,t in [('0.7476','0.1836'),('0.74765','0.2190'),('0.74767','0.2331')]:
 f=F(v);g=sum(c[j]*comb(4,j)*f**(4-j)*(1-f)**j for j in range(5))
 assert g<0 and m<0 and g/m>F(t)
 print(v,'mass strictly exceeds',t,'exact ratio',g/m)
