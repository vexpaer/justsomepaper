"""Supplementary cyclic optimizer convergence and direct Fourier sums."""
import numpy as np
from math import tanh
for n in [8,16,32,64,128,256,512,1024]:
 i=np.arange(1,n+1);N=n*(n-1)//2
 S=np.where(((i[None,:]-i[:,None])%(n+1))<=n//2,1.,-1.);np.fill_diagonal(S,0)
 d=S.sum(1);K=S+np.diag(d)
 # vertex G extended on constants (rank-one regularization).
 G=n/2*np.eye(n)-np.ones((n,n))/2-np.outer(d,d)/(2*N)+(K@K.T-np.outer(2*d,2*d)/n)/(2*(n+2))
 lam=np.linalg.solve(G+np.ones((n,n))/n,d);he=d@lam
 E=np.triu_indices(n,1);c=S[E]*(lam[E[0]]-lam[E[1]])-d@lam/N
 ac=np.bincount(E[0],weights=c,minlength=n)+np.bincount(E[1],weights=c,minlength=n)
 e=-c/2-(ac[E[0]]+ac[E[1]])/(2*(n+2))
 assert abs(e.sum())<1e-9
 div=np.bincount(E[0],weights=S[E]*e,minlength=n)-np.bincount(E[1],weights=S[E]*e,minlength=n)
 assert np.max(abs(div+d))<1e-9
 r2=N/(N+e@e);f=r2*(1+e)**2-1
 af=np.bincount(E[0],weights=f,minlength=n)+np.bincount(E[1],weights=f,minlength=n)
 hf=2*f@f-af@af/n
 coeff=(n/(n-1))**2*hf/2
 # Independent full cyclic Fourier sum
 z=np.arange(n+1);row=np.where(z<=n//2,1.,-1.);row[0]=0
 dd=np.r_[0.,d];fft=np.fft.fft(row)/(n+1);fdd=np.fft.fft(dd)/(n+1)
 lim=2*np.sum(abs(fdd)**2/(1+abs(fft)**2))
 print(n,'h(e)=',he,'Fourier',lim,'n^3 gap',coeff,'max |e|',np.max(abs(e)),flush=True)
 assert np.max(abs(he-2*(np.linalg.norm(d)**2/n)))<1.1 # sanity only
print('limit upper coefficient',4*tanh(1))
from math import atanh
from scipy.optimize import brentq
for n in (8,16,32,64,128,256,512,1024):
 R=brentq(lambda R:n-R-np.tanh(n*atanh(1/R))/R,n-1,n)
 gap=n*(n-R)
 print('Perron-deficit',n,gap,'difference from tanh1',gap-tanh(1))
 assert abs(gap-tanh(1))<2/n**2
