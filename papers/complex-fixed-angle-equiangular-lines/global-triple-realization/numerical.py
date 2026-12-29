"""Supplemental finite numerical reconstruction, not proof."""
import numpy as np
from math import sqrt
J=np.array([[0,1],[-1,0.]])
J3=np.ones((3,3));I=np.eye(2)
worst=100.;mx=0.;checks=0;largest_h=0
e=np.ones((3,1))/sqrt(3);P=np.array([[1/sqrt(2),1/sqrt(6)],[0,-2/sqrt(6)],[-1/sqrt(2),1/sqrt(6)]])
for case in ['iso','eq']:
 vals=np.linspace(.001,2**-.5,61) if case=='iso' else np.linspace(1.001,3.999,61)
 for v in vals:
  z=v if case=='iso' else .5
  t=2+4*z*z/(1+2*z) if case=='iso' else v
  k2=z*(1-2*z*z)/(1+z*(1-2*z*z)) if case=='iso' else (4-t)/(3*t)
  k2=max(0,k2)
  X=sqrt(t)*np.array([[-z,-sqrt(1-z*z)],[1,0],[-z,sqrt(1-z*z)]])
  R=X@X.T;Y=sqrt(k2)*X@J@X.T;A=R+1j*Y;C=sqrt((1-k2)/2)*X@(I+J)@X.T
  p=np.array([1,2*z,1]);mx=max(mx,np.linalg.norm(A@p),np.linalg.norm(C@p),np.linalg.norm(C.T@p))
  for powh in range(4,41):
   h=2**powh;q=h-1;E0=-(q/h)*C*C/(1+np.sqrt(1-C*C/h))
   # Stable Schur reduction of the large symmetric constant-label direction.
   Sym0=R+(E0+E0.T)/2+1j*(C.T-C)/(2*sqrt(h))
   Anti=R-(E0+E0.T)/2-1j*(C.T-C)/(2*sqrt(h))
   Off=1j*Y+(E0.T-E0)/2+1j*(C.T+C)/(2*sqrt(h))
   small=np.block([[P.T@Sym0@P,P.T@Off],[Off.conj().T@P,Anti]])
   coupling=np.concatenate((P.T@Sym0@e,Off.conj().T@e),axis=0)
   large=6*q+(e.T@Sym0@e)[0,0].real
   l=np.linalg.eigvalsh(small-coupling@coupling.conj().T/large)[0];checks+=1
   if l>0.000001:
    worst=min(worst,l);largest_h=max(largest_h,h);break
  else:raise AssertionError((case,v,l))
  assert np.max(np.abs(np.abs((J3+A)[~np.eye(3,dtype=bool)])-1))<1e-10
print('Constant core Schur reconstructions:',checks,'smallest successful margin',worst,'largest required h',largest_h,'max kernel residual',mx)
# Full finite reconstruction including singular large sectors
h=16;H=np.ones((1,1))
while H.shape[0]<h:H=np.block([[H,H],[H,-H]])
H0=H[1:,1:];q=h-1
for z in [.2,.4,.6,np.sqrt(.5)]:
 t=2+4*z*z/(1+2*z);k2=max(0,z*(1-2*z*z)/(1+z*(1-2*z*z)));X=sqrt(t)*np.array([[-z,-sqrt(1-z*z)],[1,0],[-z,sqrt(1-z*z)]])
 A=X@(I+1j*sqrt(k2)*J)@X.T;C=sqrt((1-k2)/2)*X@(I+J)@X.T
 E=np.sqrt(1-C*C/h)
 B=np.kron(np.ones((q,q)),E)+1j*np.kron(H0,C)/sqrt(h)
 G=np.block([[np.kron(np.eye(q),A)+np.ones((3*q,3*q)),B],[B.conj().T,np.kron(np.eye(q),A.conj())+np.ones((3*q,3*q))]])
 ev=np.linalg.eigvalsh(G);assert ev[0]>-1e-10 and np.count_nonzero(ev>1e-8)==2*q+4
 assert np.max(np.abs(np.abs(G[~np.eye(6*q,dtype=bool)])-1))<1e-10
print('Full finite h=16 exact-target numerical Gram rank checks: 4')
