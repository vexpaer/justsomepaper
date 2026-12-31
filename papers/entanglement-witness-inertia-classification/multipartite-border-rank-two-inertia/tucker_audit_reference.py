"""Exhaustively check downset saturation and selected exact Jacobian ranks."""
import itertools as it
from math import prod
import numpy as np
P=1009
rng=np.random.default_rng(1907)
def grid(d): return list(it.product(*(range(x) for x in d)))
def ideals(d):
    if len(d)==1:
        return [frozenset((i,) for i in range(t)) for t in range(d[0]+1)]
    prev=ideals(d[1:])
    less={a:[b for b in prev if b<=a] for a in prev}
    def extend(parts):
        if len(parts)==d[0]:
            yield frozenset((j,)+v for j,S in enumerate(parts) for v in S)
        else:
            for b in prev if not parts else less[parts[-1]]:
                yield from extend(parts+[b])
    return list(extend([]))
def rank(A):
    A=A.copy()
    row=0
    for c in range(A.shape[1]):
        ix=np.flatnonzero(A[row:,c])
        if not len(ix): continue
        j=row+int(ix[0]);A[[j,row]]=A[[row,j]]
        A[row]=A[row]*pow(int(A[row,c]),-1,P)%P
        A[row+1:]=(A[row+1:]-A[row+1:,c,None]*A[row])%P
        row+=1
        if row==A.shape[0]:break
    return row
