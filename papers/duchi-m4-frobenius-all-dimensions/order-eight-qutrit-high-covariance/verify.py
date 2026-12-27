"""Exact arithmetic for the high-spectrum qutrit gap and twelve-frame theorem."""
from fractions import Fraction as F
from math import prod
def fall(a,l):return prod(range(a-l+1,a+1)) if l<=a else 0
def NB(l,k):return F(3)**l*F(k-2,k-1)**(l//2)
def prefix_B(l):return min(NB(l,8),prod(min(3,7-j) for j in range(l)))
K=sum((fall(3,l)+prefix_B(l))*NB(6-l,12) for l in range(7))
e=F(21,100);tau=e*(1-e);H=4-tau
W=8*e-F(3,2)*e*e
S=368+K*W
target=F(prod(range(5,13)),3**7)
assert 4*tau<1 and 2*tau<F(1,2)
assert S<target
print("n12", "threshold",H, "cross weight",W,"prefix coefficient",K,"upper",S,"target",target)
for n in [10,11]:
 f=F(n,3)-n//3
 assert f*(1-f)==F(2,9)
 print("n",n,"universal covariance maximum",F(n,3)-F(2,9))
