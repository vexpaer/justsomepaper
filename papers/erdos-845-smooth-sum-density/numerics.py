"""Exact optional finite count for distinct 3-smooth sums at chosen rational ratios."""
from fractions import Fraction as Q
from sys import argv
from verify_phase import powers,subset_bits

def ratio_support(X,C,strict=False):
    W=powers(3,2,X);out=0;right=0
    cap=(1<<(X+1))-1
    for i,a in enumerate(W):
        def ok(b):
            return b*C.denominator <= a*C.numerator-(1 if strict else 0)
        right=max(i,right)
        while right+1<len(W) and ok(W[right+1]):right+=1
        if not ok(a):continue
        U=W[i+1:right+1]
        out|=(subset_bits(U,2)<<a)&cap
    return out

if __name__=='__main__':
    k=int(argv[1]) if len(argv)>1 else 21; X=1<<k
    for C in map(Q,argv[2:] or ('11/4','3','3001/1000','301/100','31/10','13/4','59049/16384','4')):
        bits=ratio_support(X,C)
        print(k,str(C),bits.bit_count(),round(bits.bit_count()/X,9),flush=True)
