from itertools import combinations
from math import comb
from hashlib import sha256
from struct import pack
B="0110000101111111011101100110111101010000000001100100011100111100101111100001011001101010111110110111000000001010101100101000101100111011011011110010100010001101100101010001111100011111100000010011011000101101100010111111011011000101110001100001110110000100000011111101000001111110"
V=list(combinations(range(8),3)); n=len(V)
E=[(i,j) for i in range(n) for j in range(i+1,n) if set(V[i]).isdisjoint(V[j])]
assert len(B)==len(E)==280
S=[[0]*n for _ in V]
for (i,j),b in zip(E,B): S[i][j]=S[j][i]=2*int(b)-1
assert all(sum(abs(x) for x in r)==10 for r in S)
assert sha256(b"".join(pack("<q",x) for r in S for x in r)).hexdigest()=="5ea3b14df2545ea9b10ff9b6e9d05a7e36a71b57c5a9cc79e321bc6e00651bca"
M=[[25*int(i==j)-sum(S[i][t]*S[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
p=1
for k in range(n):
    z=M[k][k]; assert z>0
    for i in range(k+1,n):
        for j in range(k+1,n):
            a=M[i][j]*z-M[i][k]*M[k][j]
            assert a%p==0
            M[i][j]=a//p
    p=z
assert p==209745292502231926057962220151532874045237691170224997400576
for k in range(3,51):
    for c in range(2,51):
        d=comb(k+c,k); a=comb(k+c-1,k-1)
        assert (a*a<=4*(d-1)) == (k==3 and c==2)
print("PASS: 56 positive exact Bareiss pivots; all 2352 classification controls")
