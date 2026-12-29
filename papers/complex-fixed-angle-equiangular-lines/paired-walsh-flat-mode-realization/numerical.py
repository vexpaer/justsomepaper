"""Finite numerical corroboration (not proof), using exactly admissible circulant local Grams."""
import numpy as np
from numpy.linalg import eigvalsh,norm
from walsh import signs
def gram(k,phases):
 a=np.zeros((k,k),complex)
 z=np.arange(k)
 for j,phi in enumerate(phases,1):
  w=(-1-np.cos(phi))+1j*np.sin(phi)
  a[z,(z+j)%k]=w;a[z,(z-j)%k]=w.conjugate()
 if k%2==0:a[z,(z+k//2)%k]=-2
 a[z,z]=-a.real.sum(axis=1)
 return a
def build(A,m):
 k=len(A);L=1<<(2*m);v=np.arange(k);B=np.zeros((L*k,L*k));D=np.zeros((k,k))
 j=0
 for f in range(1,(k+1)//2):
  b=np.sqrt(2/k)*np.column_stack([np.cos(2*np.pi*f*v/k),np.sin(2*np.pi*f*v/k)])
  G=b.T@A@b;r=G[0,0].real;y=G[0,1].imag
  X=b*np.sqrt(r*r-y*y)/np.sqrt(2)
  C=X@b.T;S=X@np.array([[0,1],[-1,0]])@b.T
  U=signs(m,(1<<j,0))/np.sqrt(L);V=signs(m,(1<<j,1<<j))/np.sqrt(L)
  B+=np.kron(U,C)+np.kron(V,S);D+=C*C+S*S;j+=1
 if k%2==0:
  b=(-1.)**v/np.sqrt(k);C=(b@A@b).real*np.outer(b,b)
  B+=np.kron(signs(m,(1<<j,0))/np.sqrt(L),C);D+=C*C
 AA=np.kron(np.eye(L),A);Ap=np.linalg.pinv(AA.conj(),hermitian=True,rcond=1e-10)
 assert norm(B@Ap@B.T-AA,ord='fro')<1e-8
 assert np.max(abs(D-D.mean()))<1e-9
 E=B*B-np.kron(np.ones((L,L))/L,D)
 P=np.kron(np.eye(L),np.ones((k,1)))
 assert norm(E@P)<1e-9 and norm(P.T@E)<1e-9
 return B,D
def block(A,B,m,h,theta):
 k=len(A); L=1<<(2*m);q=h-1
 # symmetric Sylvester signs with zero diagonal
 S=signs(m,(1,0));np.fill_diagonal(S,0)
 K=np.zeros((k,k));z=np.arange(k);K[z,(z+1)%k]=1;K[z,(z-1)%k]=-1
 C=np.exp(1j*theta*np.kron(S,K))
 D=np.kron(np.eye(L),A)+q*C
 E=q*np.sqrt(np.maximum(0,1-B*B/h))-1j*B/np.sqrt(h)
 return np.block([[D,E],[E.conj().T,D.conj()]])
def fit(A,B,m,h):
 # search actual theta, minimum constant-sector eigenvalue; tiny positive for exact repair
 for q in [0,1e-3,3e-3,1e-2,3e-2,0.1,0.2,0.3,0.5,0.8,1,1.5,2,3]:
  theta=q/h
  M=block(A,B,m,h,theta)
  ev=eigvalsh(M)
  if ev[0]>1e-10:return q,float(ev[0])
 return None,float(ev[0])
def full(A,B,m,h,thetac):
 k=len(A);L=1<<(2*m);q=h-1
 H=np.ones((1,1))
 while len(H)<h:H=np.block([[H,H],[H,-H]])
 H=H[1:,1:]
 S=signs(m,(1,0));np.fill_diagonal(S,0)
 K=np.zeros((k,k));z=np.arange(k);K[z,(z+1)%k]=1;K[z,(z-1)%k]=-1
 D=np.kron(np.eye(q),np.kron(np.eye(L),A))+np.kron(np.ones((q,q)),np.exp(1j*thetac/h*np.kron(S,K)))
 E=np.kron(np.ones((q,q)),np.sqrt(1-B*B/h))+1j*np.kron(H,B/np.sqrt(h))
 G=np.block([[D,E],[E.conj().T,D.conj()]])
 assert np.max(np.abs(np.abs(G-np.diag(np.diag(G)))-(1-np.eye(len(G)))))<1e-9
 ev=eigvalsh(G)
 assert ev[0]>-1e-7
 rank=int(sum(ev>1e-7));bound=L*(q-1)*(k-1)+2*L*k
 assert rank<=bound
 return len(G),rank,bound
for k,phases in [(3,[.45]),(4,[.35])]:
 A=gram(k,phases);assert np.max(abs(A@np.ones(k)))<1e-9
 assert eigvalsh(A)[1]>0
 assert max(abs(abs((A+np.ones((k,k)))[~np.eye(k,dtype=bool)])-1))<1e-9
 m=max(2,k//2)
 B,D=build(A,m)
 for h in (16,64,256,1024):
  if np.max(B*B)>=h:continue
  c,e=fit(A,B,m,h)
  if c is not None:
   print(f'k={k} L={1<<(2*m)} h={h} theta={c}/h, min constant eigenvalue={e:.9g}, t={A[0,0].real:.8f}',flush=True)
   if k<=4 and h<=32:print('full rank',full(A,B,m,h,c),flush=True)
   break
 else:print('no finite repair found at this macro size',k,flush=True)
