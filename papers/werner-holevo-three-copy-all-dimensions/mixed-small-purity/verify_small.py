#!/usr/bin/env python3
from fractions import Fraction as F

X3=(1,-1); Y3=(1,2)
assert tuple(F(1,3)*x+F(1,6)*y for x,y in zip(X3,Y3))==(F(1,2),0)
assert tuple(F(1,3)*x+F(2,3)*y for x,y in zip(X3,Y3))==(1,1)
values={4:(F(3,28),F(7,12)),5:(F(1,30),F(3,5)),6:(F(0),F(12,19))}
for d,(q,k) in values.items():
    L=d*(d-1)*(d-2)
    A,B,C=(F(L+2*d*d-2*d+2,L),F(L-d*d+d+2,L),F(L-2,L))
    X=(1,1,-1);Y=(F(-2*(d+1),d-2),1,F(2,d-2));Z=(A,B,C)
    tau0=F(2,d*(d-1));tau1=F(1,d)
    assert tuple(tau0*x+tau1*y+z for x,y,z in zip(X,Y,Z))==(1,1,1)
    assert 0<=q<=tau1
    u=tuple(k*(tau0*x+q*y+z) for x,y,z in zip(X,Y,Z))
    assert all(v>=a for v,a in zip(u,(1,F(1,2),0)))
    q0=(A-2*B-tau0)/(2-Y[0])
    assert q==max(F(0),min(tau1,q0))
    assert k==max(1/(A+tau0+q*Y[0]),F(1,2)/(B+tau0+q))
    mu=F(3*(L+2),2*(2*L+d*d-d+4))
    assert k<mu
    print(d,k,'dual',u,'beats',mu)
print('All small-dimensional absolute-dominance certificates pass.')

for d in range(4,101):
    L=d*(d-1)*(d-2)
    a=F(2*(d+1),d-2)
    A,B,C=(F(L+2*d*d-2*d+2,L),F(L-d*d+d+2,L),F(L-2,L))
    x=d-4
    assert L*(d-2)*(a*B-A)==x**4+13*x**3+56*x**2+88*x+40
    assert a*B>A
    assert (a+2)/(2*(a+1))==F(2*d-1,3*d)
    assert (a-2)/(2*(a+1))==F(1,d)
    assert (a-1)/(a+1)==F(d+4,3*d)
    if d in (4,5): assert F(2*d-1,3*d)==values[d][1]
print("Primal witnesses and both exact relaxation exponents pass.")
