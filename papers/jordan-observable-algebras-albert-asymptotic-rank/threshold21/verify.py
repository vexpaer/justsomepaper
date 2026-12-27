"""Exact rational-power certificate for dimension-21 mixed-trace separation.

Run with Python 3. No floating point or third-party dependencies.
"""
from fractions import Fraction as F
from math import prod

M, N, S = 240, 17280, 10**6
x, y = F(11, 12), F(11, 36)
assert (2*x-1)**2 == 1-y and 2*x+y >= 2
BP = [[4,2,2,27,28],[5,2,3,10,51],[6,3,3,27,28],[7,3,4,14,44],[8,4,4,27,28],[9,4,5,16,41],[10,5,5,27,28],[11,5,6,18,38],[12,6,6,27,28],[13,6,7,18,38],[14,7,7,27,28],[15,7,8,22,33],[16,8,8,27,28],[17,8,9,22,33],[18,9,9,27,28],[19,9,10,22,33],[20,10,10,27,28],[21,10,11,22,33]]
MP = [[4,1,3,92,55],[5,1,4,83,54],[6,1,5,103,54],[7,1,6,112,53],[8,1,7,127,50],[9,1,8,145,45],[10,1,9,151,43],[11,1,10,159,40],[12,1,11,169,36],[13,1,12,174,34],[14,2,12,118,52],[15,2,13,123,51],[16,2,14,135,48],[17,2,15,135,48],[18,2,16,145,45],[19,2,17,148,44],[20,2,18,151,43],[21,2,19,159,40]]
B = {2:1887746,3:3097829,4:4445006,5:5823445,6:7295753,7:8813943,8:10392390,9:11990105,10:13642697,11:15332753,12:17058169,13:18811559,14:20597741,15:22414160,16:24257794,17:26123701,18:28007645,19:29928808,20:31859366,21:33826511}
U = {2:1000000,3:7494146,4:12241234,5:19722567,6:29537169,7:41528902,8:55584213,9:71751294,10:90002158,11:110378617,12:132903717,13:157650438,14:184875405,15:214431187,16:246314002,17:280611923,18:317212848,19:356202588,20:397425939,21:441128206}
assert B[2]**12 <= S**12 * 2**11
assert B[3]**108 <= (3*S)**108 * 2**5
assert U[2] == S and U[3]**6 <= S**6 * 3**11
tested = 3

def integral(k):
    k = F(k)
    assert k.denominator == 1 and k >= 0
    return k.numerator

def hden(ps):
    ns = [integral(N*p) for p in ps]
    assert sum(ns) == N
    return prod(k**k for k in ns if k)

def check(v, terms, marginals):
    global tested
    num = N**N * S**N
    den = max(map(hden, marginals))
    for b, e, s in terms:
        k = integral(N*e)
        num *= b**k
        den *= s**k
    assert v**N * den <= num
    tested += 1

for j,d,e,i,k in BP:
    assert d+e == j and d >= 2 and e >= 2 and i+k <= M
    p,q = F(i,M), F(k,M)
    r = (1-p-q)/2
    check(B[j], [(B[d],p,S),(B[e],q,S),(d*e,(x+y)*r,1)],
          [[p+r,q+r],[p,2*r,q]])
for j,d,e,i,h in MP:
    assert d+e == j and d >= 1 and e >= 3 and i+h <= M
    p,w = F(i,M), F(h,M)
    z = 1-p-w
    check(U[j], [(U[e],p,S),(B[e],w,S),(d,x*w,1),(e,2*x*z,1),(d,y*z,1)],
          [[w/2,w/2,1-w],[p+w/2,1-p-w/2]])
assert U[21] == 441128206 > 441*S
print("PASS:", tested, "exact integer-power comparisons; m21 >= 441.128206")
