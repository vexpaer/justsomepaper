import numpy as np
from scipy.linalg import null_space
from scipy.optimize import brentq
from math import sqrt
t0=brentq(lambda t:5*t**3-18*t**2-36*t+72,4.4,4.5)
def setup(t,m,c=10):
 a=(t-12/t)/2;y=sqrt(1-(a-1)**2);r=t+a;lam=2*t-2*a;b=6/t
 v=np.array([b,b,b,-3.]);v/=np.linalg.norm(v)
 Q=np.array([[1/sqrt(2),1/sqrt(6)],[-1/sqrt(2),1/sqrt(6)],[0,-2/sqrt(6)],[0,0.]])
 J=np.array([[0,1],[-1,0.]])
 R=r*Q@Q.T+lam*np.outer(v,v)
 Y=sqrt(3)*y*Q@J@Q.T
 A=R+1j*Y
 kappa=sqrt(3)*y/r
 C=[lam*np.outer(v,v), r*sqrt((1-kappa*kappa)/2)*Q@Q.T,r*sqrt((1-kappa*kappa)/2)*Q@J@Q.T]
 q=1<<m;L=q*q;poly={3:0b1011,4:0b10011,5:0b100101,6:0b1000011}[m]
 def mul(a,b):
  z=0
  while b:
   if b&1:z^=a
   b>>=1;a<<=1
   if a&q:a^=poly
  return z
 def tr(a):
  u=a;z=a
  for j in range(m-1):u=mul(u,u);z^=u
  return z
 def f(z):return np.array([1-2*tr(mul(z,mul(i//q,i%q))) for i in range(L)])
 B=sum(f(z)[:,None,None]*C0/sqrt(L) for z,C0 in zip((1,2,4),C))
 K=np.array([[0,1,-1,0],[-1,0,1,0],[1,-1,0,0],[0,0,0,0.]])
 signs=f(1);signs[0]=0
 return A,B,K,signs
def fw(x):
 x=x.copy()
 for k in range(int(np.log2(len(x)))):
  a=x.reshape(-1,2,1<<k,*x.shape[1:]);u=a[:,0].copy();v=a[:,1].copy();a[:,0]=u+v;a[:,1]=u-v
 return x
def check(t,m,h,c):
 A,B,K,sign=setup(t,m);L=len(B);q=h-1;eta=1/sqrt(L)
 theta=sqrt(c*eta/(L*h*h))
 phase=theta*sign[:,None,None]*K[None,:,:]
 Rm=q*(-2*np.sin(phase/2)**2+1j*np.sin(phase))
 Rf=fw(Rm)
 s=B*B/h
 cross=q*(-s/(1+np.sqrt(1-s)))-1j*B/sqrt(h)
 Cf=fw(cross)
 G=np.zeros((L,8,8),complex);G[:,:4,:4]=A+Rf;G[:,4:,4:]=A.conj()+Rf
 G[:,:4,4:]=Cf;G[:,4:,:4]=Cf.conj().transpose(0,2,1)
 # top on zero macro, Schur eliminate normalized all-one direction stably
 u=np.ones(8)/sqrt(8);E=null_space(u.reshape(1,8));Z=G[0];f=E.T@Z@u;S=E.T@Z@E-np.outer(f,f.conj())/(8*q*L+u@Z@u)
 return np.linalg.eigvalsh(S)[0],np.linalg.eigvalsh(G[1:])[:,0].min()
for t in [4.2,t0,4.49]:
 for m in [3,4,5]:
  for h in [128,1024,8192]:
   for c in [10]:
    a,b=check(t,m,h,c)
    print(f'{t:.12f} m{m} h{h} c{c} const {a:.6g} nonconst {b:.6g}',flush=True)
