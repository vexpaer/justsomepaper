"""Independent finite-field construction and exact integer-congruence verifier.
Only approximate Cholesky guesses used to choose witness C. All matrix
identities and positive-definiteness tests are exact integer inequalities.
"""
from itertools import product
import json, numpy as np
from scipy.sparse import csr_matrix

def graph(q):
    ns=next(z for z in range(2,q) if pow(z,(q-1)//2,q)==q-1)
    pts=[]
    for lead in range(3):
        for z in product(product(range(q),repeat=2),repeat=2-lead):
            u=((0,0),)*lead+((1,0),)+z
            if sum((a*a-ns*b*b) for a,b in u)%q:pts.append(u)
    P=np.array(pts,dtype=np.int64)
    a,b=P[:,:,0],P[:,:,1]
    A=(((a@a.T-ns*b@b.T)%q==0)&((b@a.T-a@b.T)%q==0)).astype(np.int64)
    # independently check norm via coordinatewise conjugation, and adjacency
    # through a second exact field multiplication expansion.
    u=P[:,None,:,:];v=P[None,:,:,:]
    h0=(u[:,:,:,0]*v[:,:,:,0]-ns*u[:,:,:,1]*v[:,:,:,1]).sum(axis=2)%q
    h1=(u[:,:,:,1]*v[:,:,:,0]-u[:,:,:,0]*v[:,:,:,1]).sum(axis=2)%q
    assert np.array_equal(A, (h0==0)&(h1==0))
    return A

def cert(q,filename,T):
    A=graph(q);n=len(A);d=q*(q-1)
    assert n==q*q*(q*q-q+1)
    assert (A==A.T).all() and not np.any(np.diag(A)) and np.all(A.sum(1)==d)
    # exact polynomial: (A^2-q^2 I)(A+I)=q(q-2)J.
    # consequent connectedness (at eigen d, coefficient !=0) and
    # nonprincipal spectrum subset {-q,-1,q}; also triangle exists.
    I=np.eye(n,dtype=np.int64)
    P=csr_matrix(A)@csr_matrix(A)-q*q*csr_matrix(I)
    assert np.all((P@csr_matrix(A+I)).toarray()==q*(q-2))
    assert np.any((csr_matrix(A)@csr_matrix(A)).multiply(A).data>0)
    assert q*q<4*(d-1)
    E=np.argwhere(np.triu(A,1));i,j=E.T
    signs=np.array(json.load(open(filename))['signs'],dtype=np.int64)
    assert np.array_equal(np.abs(signs),np.ones(len(E),dtype=np.int64))
    S=np.zeros_like(A);S[i,j]=S[j,i]=signs
    assert np.array_equal(abs(S),A)
    M=T*I-(csr_matrix(S)@csr_matrix(S)).toarray()
    # The real-valued computation below ONLY proposes an integer witness C.
    # np.linalg.cholesky failure means no certificate, never acceptance.
    L=np.linalg.cholesky(M.astype(float))
    C=np.rint(10**4*np.linalg.inv(L)).astype(np.int64)
    C=np.tril(C)
    assert np.all(np.diag(C)>0)
    # exact product with checked absolute summation bounds for int64
    maxC=int(abs(C).max());maxM=int(abs(M).sum(0).max())
    assert maxC*maxM < 2**63
    Q=C@M
    assert n*int(abs(Q).max())*maxC < 2**63
    G=Q@C.T
    assert (G==G.T).all()
    assert n*int(abs(G).max())<2**63
    diagonal=np.diag(G)
    margin=2*diagonal-abs(G).sum(1)
    assert np.all(margin>0)
    assert T<4*(d-1)
    print(f'q={q} n={n} d={d} edges={len(E)} bound sqrt({T}), integer congruence positive margin {int(margin.min())}, largest abs C={maxC}',flush=True)
for q,f,T in [(3,'q3.json',17),(5,'q5.json',73),(7,'q7early.json',162)]:
 cert(q,f,T)
