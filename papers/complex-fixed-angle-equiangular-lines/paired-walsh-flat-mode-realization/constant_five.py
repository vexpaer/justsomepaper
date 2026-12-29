import numpy as np
from numpy.linalg import eigvalsh
from walsh import signs
def components(k,phases,m):
 L=1<<(2*m); ph=np.zeros(k);t=0;row=np.zeros(k,complex)
 for j,p in enumerate(phases,1):
  row[j]=-1-np.cos(p)+1j*np.sin(p);row[k-j]=row[j].conj()
 if k%2==0:row[k//2]=-2
 row[0]=-row.real.sum(); spec=np.fft.fft(row).real
 b=np.zeros((k,L,L));v=np.arange(k);j=0
 for f in range(1,(k+1)//2):
  u=signs(m,(1<<j,0))/np.sqrt(L);w=signs(m,(1<<j,1<<j))/np.sqrt(L)
  coef=np.sqrt(spec[f]*spec[k-f])*np.sqrt(2)/k
  b+=coef*(np.cos(2*np.pi*f*v/k)[:,None,None]*u+np.sin(2*np.pi*f*v/k)[:,None,None]*w);j+=1
 if k%2==0:b+=spec[k//2]/k*((-1.)**v)[:,None,None]*signs(m,(1<<j,0))/np.sqrt(L)
 return spec,b,row[0].real
def evalc(k,m,h,c,spec,b,S,K):
 L=1<<(2*m); q=h-1; theta=c/h
 E=np.fft.fft(q*np.sqrt(1-b*b/h)-1j*b/np.sqrt(h),axis=0)
 M=np.fft.fft(np.exp(1j*theta*K[:,None,None]*S[None,:,:])*q,axis=0)
 N=np.fft.fft(np.exp(-1j*theta*K[:,None,None]*S[None,:,:])*q,axis=0)
 vals=[]
 for f in range(k):
  a=M[f]+spec[f]*np.eye(L); d=N[f]+spec[(-f)%k]*np.eye(L); c=E[f]
  C=np.block([[a,c],[c.conj().T,d]])
  vals.append(eigvalsh(C)[0])
 return np.array(vals)
k=5;m=3;L=1<<(2*m);h=64;c=0.6693330196979608
spec,b,t=components(k,[.2,.4],m)
S=signs(m,(1,0));np.fill_diagonal(S,0)
K=2*np.sum([np.sin(2*np.pi*f*np.arange(k)/k) for f in range(1,(k+1)//2)],axis=0)/k
ev=evalc(k,m,h,c,spec,b,S,K)
assert min(ev)>1e-10
print("PASS k=5 constant core",L,h,c,min(ev),t)
