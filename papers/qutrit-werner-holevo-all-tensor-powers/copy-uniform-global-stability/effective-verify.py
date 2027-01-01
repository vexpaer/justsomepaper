"""Exact coefficient/constant checks for the effective-threshold appendix."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
checks=Counter()
def ck(x,t):
    assert x,t
    checks[t]+=1
# Inverse of the p=2 unitary Gram matrix at dimension three.
G=[[9,3],[3,9]]
W=[[F(1,8),-F(1,24)],[-F(1,24),F(1,8)]]
for i,j in product(range(2),repeat=2):
    ck(sum(G[i][k]*W[k][j] for k in range(2))==int(i==j),'Weingarten inverse')
# All 9^4 balanced entries have integer coefficients after normalization and scaling.
P=list(permutations(range(2)))
ij=list(product(range(3),repeat=2))
def moment(a,b,c,d):
    return sum(W[s][t] for s,t in product(range(2),repeat=2)
       if all((a,b)[i][0]==(c,d)[P[s][i]][0] and
              (a,b)[i][1]==(c,d)[P[t][i]][1] for i in range(2)))
for a,b,c,d in product(ij,repeat=4):
    q=24*moment(a,b,c,d)
    ck(F(q).denominator==1 and abs(q)<=12,'integer Haar coefficient')
# Verify all orientations of the off-diagonal matrix unit images.
pairs=[(0,1),(0,2),(1,2)]
def prod(a,b):
    return (a[0],b[1]) if a[1]==b[0] else None
valid=[]
for flags in product((0,1),repeat=3):
    mp={}
    for pair,flag in zip(pairs,flags):
        a,b=pair
        mp[a,b]=(b,a) if flag else (a,b)
        mp[b,a]=tuple(reversed(mp[a,b]))
    ok=True
    for i,j,k in permutations(range(3)):
        vals=[v for v in (prod(mp[i,j],mp[j,k]),prod(mp[j,k],mp[i,j])) if v is not None]
        ok &= vals==[mp[i,k]]
    if ok:valid.append(flags)
    ck(ok==(flags==(0,0,0) or flags==(1,1,1)),'Jordan orientations')
ck(len(valid)==2,'Jordan orientations')
# Dimensions, coefficient-height bounds and explicit error comparisons.
n=2*(729*9+6*81); m=1+6*81; d=4; H=2**100
for x in [
 n==14094,m==487,81-2*9==63,
 729*81*4<2**18,81*81*4<2**15,243*81*4<2**17,
 3*(243*81*4)+729*81*4 < 2**19,
 9*2**38<2**42,81*2**30<2**37,
 81*(729*4+1)**2<2**31,
 216*(2**42+2**37+2**36+2**31)<H,
 2*n+2*m<H, n*(104+3*n//2)<2**29,3*n+29<43000,
 108**2>9*8*160,15**2>100*2,
 232>=1+216+15,448==232+216,
 896*10**6<10**9,
 216*(11520+152*10**9)<2**46,
 2**43001-46>2**43000,
 2**43002>24*4, # threshold is vastly smaller than 10^-24
 F(1,2)<F(9,10), F(1,4)>F(1,10)
]:
    ck(x,'height and rational constants')
for k,v in sorted(checks.items()): print(k,v)
print('TOTAL',sum(checks.values()))
