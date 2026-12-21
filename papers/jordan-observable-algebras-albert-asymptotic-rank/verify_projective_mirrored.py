"""Integer replay of the mirrored incidence Gram; no floating PSD tests."""
from random import Random
import numpy as np
from verify_projective_uniform_window import SETS, matching

rng = Random(21120618)
counts = 0
for q, ds in SETS.items():
    n = q*q+q+1
    k = q+1
    I = np.eye(n, dtype=np.int64)
    J = np.ones((n,n), dtype=np.int64)
    raw = np.array([[(j-i)%n in ds for j in range(n)] for i in range(n)], dtype=np.int64)
    adj = [set(np.flatnonzero(row)) for row in raw]
    for f in [tuple((i+j)%n for i in range(n)) for j in ds] + [matching(adj,rng) for _ in range(12)]:
        N = raw[:,f]
        assert np.all(N@N.T == q*I+J) and np.all(N.T@N == q*I+J)
        assert np.all(np.diag(N@N) == 1)
        mask = (N-I) == 1
        for a,b,c in [(2,2,1),(3,4,0),(5,4,3)]:
            # These represent unnormalized coefficients (a sqrt(q), b, c).
            V = a*q*I + b*N.T + c*N
            W = a*q*I + c*N.T + b*N
            row = a*q+(b+c)*k
            C = (n*V-row*J)
            E = (n*W-row*J)
            assert np.all(C.sum(axis=0)==0) and np.all(E.sum(axis=0)==0)
            norm = n*n*((a*q)**2+k*(b*b+c*c)+2*a*q*(b+c)+2*b*c)-n*row*row
            G = C.T@E
            assert np.all(np.diag(C.T@C)==norm) and np.all(np.diag(E.T@E)==norm)
            assert np.all(np.diag(G)==norm-q*n*n*(b-c)**2)
            assert np.all(G[mask]>=n*n*2*a*q*b-n*row*row)
            for S in (C.T@C,E.T@E,G):
                assert int(np.min(S))>=-n*row*row
                counts+=n*n
for q in range(6,10006):
    n=q*q+q+1
    assert 4*n+8*q <= q*n
print(f"{counts} exact Gram inequalities; 10000 centering inequalities")
