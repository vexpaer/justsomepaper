"""Verify the finite-dimensional operator identities by exact rational block arithmetic."""
from itertools import product
from math import comb
from fractions import Fraction as Q
from flint import fmpq_mat,fmpq
for r in range(1,7):
 d=2**(r+1)
 V=list(product((0,1),repeat=r+1))
 def sym(v,w):return Q(1,comb(len(v),sum(v))) if sum(v)==sum(w) else Q(0)
 G=[[sym(v,w) for w in V] for v in V]
 Q0=[[(sym(v[1:],w[1:]) if v[0]==w[0] else Q(0)) for w in V] for v in V]
 M=[[x-y for x,y in zip(a,b)] for a,b in zip(Q0,G)]
 ix={q:i for i,q in enumerate(V)}
 def sharp(H):
  # iY: |0> -> -|1>, |1> -> |0>, so flip and multiply signs.
  return [[(-1)**(v[0]+w[0])*H[ix[(1-w[0],)+v[1:]]][ix[(1-v[0],)+w[1:]]] for w in V] for v in V]
 A=sharp(G);B=sharp(M)
 assert all(A[i][j]==Q(r+2,r+1)*Q0[i][j]-G[i][j] for i in range(d) for j in range(d))
 assert all(B[i][j]==G[i][j]-Q0[i][j]/(r+1) for i in range(d) for j in range(d))
 assert all(A[i][j]/((r+1)*(r+2))+B[i][j]/(r+1)==G[i][j]/(r+2) for i in range(d) for j in range(d))
 assert sum(G[i][i] for i in range(d))==r+2 and sum(M[i][i] for i in range(d))==r
 print('exact r=',r,'complementary partial transpose identities')
