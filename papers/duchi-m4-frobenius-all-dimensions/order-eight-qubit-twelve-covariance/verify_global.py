from fractions import Fraction as F
from math import comb
# exact coefficient comparison at three arguments establishes quadratic identity
def bound(t):
 x=F(32,11);x2=F(384,55)+F(56,495)*t
 e2=(7*t-48)/165
 R=7*(96+t)/132
 T=F(336,1320)*(125-8+(t*t/12-6*t+120)/8)
 return 273+20*x+5*x2-20*R-2*T+2*(72+3*x+e2)
for t in map(F,[0,1,2,48,88,95,144]):
 assert bound(t)==F(19687,55)-F(14,495)*t-F(7,1320)*t*t
 assert bound(t)-315==-(21*t*t+112*t-170064)/3960
for x in [F(49,9),F(16)]:
 assert -F(85,3)+7*x-F(23,80)*x*x>0
assert bound(F(88))<315<bound(F(87))
assert bound(F(95))<315
assert comb(12,8)*315==155925
print('All exact envelope endpoints and global rational identities PASS; F>=88 sufficient.')
