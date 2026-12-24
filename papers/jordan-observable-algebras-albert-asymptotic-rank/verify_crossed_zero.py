"""Exact rational entropy certificate and signed coefficient replay."""
import sys
from pathlib import Path
from math import prod
from itertools import product
from collections import defaultdict
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_zero_grade as prior
assert prior.A[22]>=406900000 and prior.A[24]>=407300000
# h(q)+(1-q)>1 for q=483/625 (same as h(142/625)+142/625)
assert 1250**142*625**483>2**625*142**142*483**483
# Z_22,24 >1243, split smaller part 11+11.
assert 2**2500*(24**2*11)**1449*(11**2*24)**426>1243**2500
# alpha=386/1000, beta=441/1000, v=173/1000; M=4000.
M=4000
def hd(xs):
    assert sum(xs)==M
    return prod(x**x for x in xs if x)
den=max(hd([1654,1654,692]),hd([772,882,2346]))
N=M**M*4069**772*4073**882*22**3639*24**3804*1243**692
D=den*10000**1654
assert N>D*2120**M
# asymptotic improvement using rational lower ratio 1.056 and liminf C>.4078.
assert 1056**2500<1000**2500*2**199
assert 4078**483*2**625<10000**483
M=2000
den=max(hd([872,872,256]),hd([436,436,1128]))
N=M**M*4078**872*1056**256
D=den*10000**872*1000**256
assert N**4*10000**(4*M)>D**4*3841**(4*M)*2**(9*M)
print('PASS a=46 >2120; asymptotic coefficient >.3841')
# Direct signed cross-zero blocks. A_d branch has sign eps on both cross
# factors; A_e branch likewise, depending on fixed canonical orientation.
checks=0
for d in range(2,9):
 for e in range(2,9):
  for s in range(1,d):
   ranges=[range(s),range(s,d)]
   g=lambda i:int(i>=s)
   for eps in (1,-1):
    actual=defaultdict(dict)
    # Generate entries by selecting actual tr(AST) summands, then
    # translate the crossed S,T coordinates to the canonical d-by-e matrix.
    for i,j,k in product(range(d+e),repeat=3):
      if (i<d)!=(k<d) or (i<d)==(j<d):continue
      S,cs=prior.canon(i,j,eps);T,ct=prior.canon(j,k,eps)
      assert S and T
      gradeS=g(S[0]);gradeT=g(T[0])
      if i<d:
        A=('d',k,i);gradeA=g(k)-g(i)
      else:
        A=('e',k-d,i-d);gradeA=0
      key=(A,(S[0],S[1]-d),(T[0],T[1]-d))
      actual[(gradeA,gradeS,gradeT)][key]=cs*ct
    for p,q in ((0,1),(1,0)):
      B=actual[(q-p,p,q)]
      expect={(('d',k,i),(i,j),(k,j)):eps for i,k,j in product(ranges[p],ranges[q],range(e))}
      assert B==expect and len(B)==len(ranges[p])*len(ranges[q])*e
      checks+=len(B)
    for p in (0,1):
      B={k:v for k,v in actual[(0,p,p)].items() if k[0][0]=='e'}
      expect={(('e',k,i),(j,i),(j,k)):eps for i,k,j in product(range(e),range(e),ranges[p])}
      assert B==expect and len(B)==e*e*len(ranges[p])
      checks+=len(B)
print('independent signed crossed-zero coordinate checks',checks)
