# Integer inequalities in the high-cut contradiction; check all four parity branches.
from fractions import Fraction as F
n=0
for d in range(1,301):
 q=10*d//3+1;p3=6 if d==1 else 9 if d==2 else (7*d+3)//2
 for t in list(range(3,151))+[999,1000,1001]:
  k1=t//2;k2=t-k1;e=F(1,2) if t%2==0 else F(t-1,t)
  T=4*d+t-1 if t%2==0 else 4*d+1 if t==3 else 6*d+t-2
  p=3*d+1 if t%2==0 else p3
  q0=3*d+1 if t%2==0 else q
  tp=t*(p-d)-T+1;tq=t*(q0-d)-T+1
  assert min(tp,tq)>t*d
  assert F(k1,t)*T-e*2*d>k1-1
  c=lambda k:int(F(t,k2)*(k2-1+e*k))
  k=1
  # exact minimum k such that floor(...) >= T
  z=(F(T*k2,t)-(k2-1))/e
  k=-(-z.numerator//z.denominator)
  assert c(k)>=T and c(k-1)<T
  assert k>2*d+1
  assert (k-1-2*d)*tp+d*(t*p-t*d-c(k))>d*t*p
  n+=1
 for q2 in range(q,4*d+2):
  T=min(2*q2-4*d,4*d)
  p=((T-1-d)*(2*d+T-1)+d)//(2*(T-1-2*d))+1
  tp=2*p-2*d-T+1;tq=2*q2-2*d-T+1
  assert min(tp,tq)>2*d and T>2*d
  assert (T-1-d)*tp-d>2*d*p
  n+=1
print(n,'integer high-cut boundary checks PASS')
