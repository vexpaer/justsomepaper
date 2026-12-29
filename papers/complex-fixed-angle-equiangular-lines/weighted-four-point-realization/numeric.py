"""Supplementary constant-core checks, not proof."""
import numpy as np
from scipy.linalg import null_space,hadamard,eigvalsh
from itertools import product
# GF(2^m) irreducible polynomials
polys={3:11,4:19,5:37,6:67,7:131}
def mul(a,b,L):
 x=0
 while b:
  if b&1:x^=a
  b>>=1;a<<=1
  if a&L:a^=polys[L.bit_length()-1]
 return x
def tr(a,L):
 x=a
 for _ in range(L.bit_length()-2):a=mul(a,a,L);x^=a
 return x
def walsh(s,L):
 return np.array([[(-1)**tr(mul(s,mul(a,b,L),L),L) for b in range(L)] for a in range(L)])/np.sqrt(L)
t=1+np.sqrt(17);b=4/t;p=np.array([1,1,b,b]);p/=np.linalg.norm(p)
X=np.column_stack([np.sqrt((t+2)/2)*np.array([1,-1,0,0]),np.sqrt(t/2)*np.array([0,0,1,-1]),np.sqrt(np.sqrt(17)/(1+b*b))*np.array([b,b,-1,-1])]);Y=X[:,[2,1,0]];A=X@X.T
K=np.outer(X[:,0],X[:,1])-np.outer(X[:,1],X[:,0]);K/=np.linalg.norm(K)
for L in [8,16,32,64,128]:
 B=sum(np.kron(walsh(1<<i,L),np.outer(X[:,i],Y[:,i])) for i in range(3));eta=L**-.5
 S=hadamard(L)-np.diag(np.diag(hadamard(L)));n=4*L
 Z=null_space(np.ones((1,2*n)));ones=np.ones(2*n)/np.sqrt(2*n)
 for h in [32,128,512,2048,8192]:
  q=h-1
  D=-q*B*B/(h*(1+np.sqrt(1-B*B/h)))-1j*B/np.sqrt(h)
  for c in [.03,.1,.3,1,3,10,30]:
   th=np.sqrt(c*eta/(L*h*h));V=np.kron(S,K)*th
   C=np.kron(np.eye(L),A)+q*(-2*np.sin(V/2)**2+1j*np.sin(V))
   M=np.block([[C,D],[D.conj().T,C]])
   cr=Z.conj().T@M@ones;den=2*n*q+(ones@M@ones).real
   val=eigvalsh(Z.conj().T@M@Z-np.outer(cr,cr.conj())/den,subset_by_index=(0,0))[0]
   if val>1e-10:
    print("L",L,"h",h,"c",c,"Schur margin",val,flush=True);break
  else: print("L",L,"h",h,"no finite success at tested c",flush=True)
# Full small diamond Gram and paw single-core Gram.
L=8;h=16;q=h-1;eta=L**-.5;c=.03;th=np.sqrt(c*eta/(L*h*h))
B=sum(np.kron(walsh(1<<i,L),np.outer(X[:,i],Y[:,i])) for i in range(3))
S=hadamard(L)-np.diag(np.diag(hadamard(L)));V=np.kron(S,K)*th
A0=np.kron(np.eye(q),np.kron(np.eye(L),A))+np.kron(np.ones((q,q)),np.exp(1j*V))
E=np.kron(np.ones((q,q)),np.sqrt(1-B*B/h))+1j*np.kron(hadamard(h)[1:,1:]/np.sqrt(h),B)
G=np.block([[A0,E],[E.conj().T,A0]]);w=np.linalg.eigvalsh(G)
assert np.max(np.abs(np.abs(G-np.diag(np.diag(G)))- (np.ones(G.shape)-np.eye(len(G)))))<1e-11
assert w[0]>-1e-8 and np.count_nonzero(w>1e-8)==L*(q-1)*3+2*L*4
print("Full diamond",len(G),"rank",np.count_nonzero(w>1e-8),"min eigen",w[0])
J=np.array([[0,1,1,1],[1,0,1,0],[1,1,0,0],[1,0,0,0]])
t=2*np.linalg.eigvalsh(J)[-1];A=t*np.eye(4)-2*J;v=np.array([0,-1,2,-1]);w=A@v;C=A-2*np.outer(w,w)/(v@w)
h=128;q=h-1;A0=np.kron(np.eye(q),A)+np.ones((q*4,q*4));E=np.kron(np.ones((q,q)),np.sqrt(1-C*C/h))+1j*np.kron(hadamard(h)[1:,1:]/np.sqrt(h),C)
G=np.block([[A0,E],[E.conj().T,A0]]);w=np.linalg.eigvalsh(G)
assert np.max(np.abs(np.abs(G-np.diag(np.diag(G)))-(np.ones(G.shape)-np.eye(len(G)))))<1e-11
assert w[0]>-1e-8 and np.count_nonzero(w>1e-8)==(q-1)*3+8
print("Full paw",len(G),"rank",np.count_nonzero(w>1e-8),"min eigen",w[0])
