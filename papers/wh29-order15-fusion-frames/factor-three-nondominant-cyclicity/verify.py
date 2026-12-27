from fractions import Fraction as F
from math import isqrt
# Exact rational bounds underlying the argument.
checks=0
for b in range(5,10005):
 assert 4*(F(b)+F(2,3)) < 3*(2*b-F(5,4))
 checks+=1
# For p>=5, 1/p + (p-1)/(p sqrt(p)) < 2/3.
for p in range(5,5000):
 assert p*(2*p-3)**2 > 9*(p-1)**2
 checks+=1
for q in range(7,5000):
 assert q*(q-2)**2 > 4*(q-1)**2
 checks+=1
for i in range(10001):
 t=F(i,10000)
 assert F(2+11*t*t-4*t**4,9)-t==F(1,9)*(1-t)*(2*t-1)**2*(t+2)>=0
 checks+=1
assert F(11,24)==F(7+4,4*(7-1))
assert F(216,11)>3 and F(45,2)>3 and 36>3
print(f"PASS {checks} exact scalar comparisons and polynomial samples; no formal proof or SIC existence test")
