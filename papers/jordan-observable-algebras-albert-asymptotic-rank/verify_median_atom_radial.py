"""Exact certificate for the strengthened reflected three-direction bound."""
from itertools import product
from math import factorial, comb
from sympy import Poly, QQ, Rational as R, symbols
u,v,t=symbols('u v t')
def P(x): return Poly(x,u,v,t,domain=QQ)
K=P((27+5*u)/50)
V,Tpar=P(v),P(t)
a=1-K*K
x=K*K-V*K*(K-R(1,2))
d=K*K-x
b=x+K*(1-K)
p,L=5-4*K,2-K
P2=16*a*L**2
D0=4*p**2-P2
T0=P2-4*a*L*p-2*K*p**2
U=1-x
def bern(poly):
    sizes=tuple(int(poly.degree(i)) for i in range(3))
    out={idx:0 for idx in product(*(range(n+1) for n in sizes))}
    for powers,c in poly.terms():
        r=c
        for n,j in zip(sizes,powers): r*=factorial(j)*factorial(n-j)
        for idx in product(*(range(j,n+1) for n,j in zip(sizes,powers))):
            out[idx]+=r*comb(idx[0],powers[0])*comb(idx[1],powers[1])*comb(idx[2],powers[2])
    return sizes,out
def halves(sizes,vals,axis):
    lo,hi={},{}
    n=sizes[axis]
    others=[0,1,2]; others.remove(axis)
    for ij in product(*(range(sizes[k]+1) for k in others)):
        at=[0,0,0]
        for k,val in zip(others,ij): at[k]=val
        line=[]
        for k in range(n+1):
            at[axis]=k; line.append(vals[tuple(at)])
        for j in range(n+1):
            at[axis]=j; lo[tuple(at)]=line[0]*2**(n-j)
            at[axis]=n-j; hi[tuple(at)]=line[-1]*2**(n-j)
            line=[x+y for x,y in zip(line,line[1:])]
    return lo,hi
def certify(poly):
    deg,val=bern(poly)
    queue=[(val,0)]
    n=mx=0
    while queue:
        a,j=queue.pop()
        mx=max(mx,j)
        if min(a.values())>=0: n+=1; continue
        assert j<12,(deg,j)
        queue.extend((b,j+1) for b in halves(deg,a,j%3))
    return n,mx
base=x*p*p*a
PP=x*a*P2
AA=b*b*p*p*a
ph=lambda sign:x*p*L*(8*a*a+4*a*d+sign*d*d)
q=lambda t:base*(x+4*b*t)+4*AA*t*t-PP*(1+t)**2+ph(-1)*(1+t)
dq=lambda t,sign:4*base*b+8*AA*t-2*PP*(1+t)+ph(sign)
assert [certify(f)[0] for f in [4*AA-PP,q(R(3,10)),q(R(3,5)),-dq(R(3,10),0),dq(R(3,5),-1),T0-R(3,10)*D0,D0/2-T0]]==[1]*7
D=D0
vals=[]
for i,T in enumerate((R(3,10)*D*(1-Tpar)+T0*Tpar,T0*(1-Tpar)+D*Tpar/2,D*(R(1,2)+Tpar/10))):
    zd=x*D**2
    zn=zd+4*b*x*T*D+4*b*b*T*T
    Qn=zn*p*p*a-P2*x*a*(D+T)**2-U*zd*p*p*a+x*L*(8*a*a+4*a*d-d*d)*p*D*(D+T)
    fac=2*T*T if i!=2 else (D*D+2*D*T+4*T*T)/6
    W=Qn*zn+fac*p*p*a*(zn-U*zd)*d*(x-(1-K)**2)
    vals.append(certify(W))
assert vals==[(1,0),(11,9),(1,0)],vals
print('PASS: exact radial endpoints, stationary-ratio bounds; tensor cells',vals)

# Close the weight interval [0,2/25], using the sharp rational deficit multiplier.
K=P(R(1,2)+u/25)
a=1-K*K
x=K*K-V*K*(K-R(1,2))
d=K*K-x
b=x+K*(1-K)
p,L=5-4*K,2-K
P2=16*a*L**2
D=4*p**2-P2
T0=P2-4*a*L*p-2*K*p**2
U=1-x
base=x*p*p*a
PP=x*a*P2
AA=b*b*p*p*a
assert [certify(f)[0] for f in [4*AA-PP,q(R(3,10)),q(R(3,5)),-dq(R(3,10),0),dq(R(3,5),-1),T0-R(3,10)*D,D/2-T0]]==[1]*7
mid=(V*Tpar/2, V/2+(1-V/2)*Tpar)
times=(R(3,10)*D*(1-Tpar)+T0*Tpar,
       *(T0*(1-w)+D*w/2 for w in mid),
       D*(R(1,2)+Tpar/10))
vals=[]
for i,T in enumerate(times):
    zd=x*D**2
    zn=zd+4*b*x*T*D+4*b*b*T*T
    Qn=zn*p*p*a-P2*x*a*(D+T)**2-U*zd*p*p*a+x*L*(8*a*a+4*a*d-d*d)*p*D*(D+T)
    fac=(T+D/2)*(4*T*T if i<3 else (D*D+2*D*T+4*T*T)/3)
    W=Qn*zn*(D+T)+fac*p*p*a*(zn-U*zd)*d*(x-(1-K)**2)
    vals.append(certify(W))
assert vals==[(1,0)]*4,vals
print('PASS: entire remaining atom interval, four exact tensor cells',vals)
