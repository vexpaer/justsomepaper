from fractions import Fraction as F
from itertools import product
# Exact balanced fourth Haar covariance in row/column indexing.
N=3
def delta(a,b):return int(a==b)
def sy(i,j,k,l,sgn):return F(delta(i,k)*delta(j,l)+sgn*delta(i,l)*delta(j,k),2)
ncheck=0
for i,j,a,b,k,l,c,d in product(range(3),repeat=8):
    r0=delta(i,k)*delta(j,l); r1=delta(i,l)*delta(j,k)
    c0=delta(a,c)*delta(b,d); c1=delta(a,d)*delta(b,c)
    actual=F(r0*c0+r1*c1,72)-F(r0*c1+r1*c0,216)
    frame=sy(i,j,k,l,1)*sy(a,b,c,d,1)/54+sy(i,j,k,l,-1)*sy(a,b,c,d,-1)/27
    assert actual==frame
    ncheck+=1
assert 6*6+3*3==45
# all constants for threshold Delta<=10^-90.
Delta=F(1,10**90);sqrtD=F(1,10**45);gamma=10**9*sqrtD;sqrtG=F(1,10**18)
assert sqrtD**2==Delta and sqrtG**2==gamma
delta=108*sqrtD
eps=200*sqrtG
zeta=500*eps
tau=6*zeta
assert delta<=sqrtG and delta<F(1,2)
assert 63**2>3888 and 2*(63+1)<200
assert eps<F(1,10**6) and 20*eps<F(1,2)
assert (40*eps)**2>=2*(20*eps)**2/(1-(5*eps)**2)
assert 45*eps<F(1,2) and 3*41==123
assert delta+246*eps<=251*eps
assert 3+1<200
assert 252**2*3<500**2
assert tau<=F(1,10**12)
assert 4*zeta+4*zeta*zeta<=tau
assert (1+zeta)**2*3<4
assert F(3,2)*2+F(1,4)+F(3,4)<10
assert 10+F(3,4)*5<17
assert 105*tau+2*zeta<F(1,2)
assert 35+210<250
assert 3*10+3*30==120
assert F(4*120+2*120,2)==360 and 4*360<=2000
assert 2*3*F(3,2)<=10
assert 2*2000+2*250*2==5000
assert 7*5000**2<15000**2
assert 2000+15000*5<80000
assert (1-zeta-15000*tau)**2>2*F(7,10)**2
assert F(80000,1)/F(7,10)<120000
assert 15000+120000+200000<10**6
assert 3*10**6+2000+F(10**6,2)<10**7
assert 2*10**7+3*10**6+10**6<3*10**7
assert 3*3*10**7<10**8
assert 10**8*tau+zeta<2*10**8*tau
assert 251*eps+2*10**8*tau<10**12*eps
assert (1-10**12*eps)**2>F(1,2)
assert (1-124*eps)**2>F(1,2)
assert 896*sqrtD<F(1,10**7)
assert Delta<F(1,10**12)
assert Delta/4<F(15,512)
assert 10**90<2**360
print('PASS',ncheck,'exact Schur covariance entries; all rational threshold/constant inequalities verified.')
print('Delta=',Delta,'gamma=',gamma,'epsilon=',eps,'tau=',tau,'final error bound=',10**12*eps)
