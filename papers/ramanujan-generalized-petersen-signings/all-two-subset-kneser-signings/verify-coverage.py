"""Verify the interval arithmetic and union of already-certified witnesses."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re
from ast import literal_eval

def pprime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
P=[p for p in range(3,1400,2) if pprime(p)]
def rad(N,p,a,k):
    y=2*(N-1)*(N-4)-a*a-k*k*p
    return y>0 and y*y>4*a*a*k*k*p
def old(N):
    q=1<<(N-1).bit_length()
    p=next(p for p in P if p>N);r=next(p for p in P if p>N and p%4==3)
    return rad(N,q,q+1,2) or rad(N,p,p+6,6) or rad(N,r,r+6,4)
assert all(old(N) for N in range(181,1029))
assert rad(1029,F(6*1029,5),F(6*1029,5)+6,6)
assert F(6*1029,5)>18**2 and F(7,5)**2<2
# Fourier bound rows are verified by verify.py.
D=10**10
fourier=[(127,1741956847072),(131,1774642149398),(139,1881828043922),(151,2004308241132),(163,2157607967798),(167,2199402795596),(179,2340385622526),(191,2463980787642)]
Fset={N for N in range(33,181) if any(N<=p and U*U<2*(N-1)*(N-4)*D*D for p,U in fourier)}
oldset={N for N in range(33,181) if old(N)}
assert len(oldset)==41 and len(Fset)==42 and len(Fset-oldset)==22
I=set()
spec=[(65,77,79,88),(78,82,83,106),(83,102,103,113),(103,109,113,142),(132,135,139,183),(140,144,151,194),(152,155,163,211)]
seen=[]
for line in Path("verify-intervals.log").read_text().splitlines():
    if line.startswith("PASS interval "):
        parts=line.split(maxsplit=6); lo,hi,p,b=map(int,parts[2:6])
        certs=re.findall(r"\(\d+, \d+\)",parts[6])
        assert len(certs)==2 and all(all(x>0 for x in literal_eval(c)) for c in certs)
        seen.append((lo,hi,p,b))
assert seen==spec
for lo,hi,p,b in spec:
    assert pprime(p) and p>hi
    assert b*b<2*(lo-1)*(lo-4)
    I.update(range(lo,hi+1))
finite=set()
for line in Path("verify.log").read_text().splitlines():
    if line.startswith("finite "):
        parts=line.split(maxsplit=5); N,p,b=map(int,parts[1:4])
        certs=literal_eval(parts[5])
        assert len(certs)==2 and all(all(x>0 for x in c)for c in certs)
        assert pprime(p) and p>N and b*b<2*(N-1)*(N-4)
        finite.add(N)
assert finite==set(range(33,60))
assert not finite&(oldset|Fset|I)
assert len(I-(oldset|Fset|finite))==58
assert oldset|Fset|finite|I==set(range(33,181))
print('R16/R19 original 41, rigorous Fourier additional 22, finite additional 27, interval additional 58: all 148/148')
print('R19 181..1028 exact odd-prime/dyadic union, Nagura >=1029; R17 covers N5..32')
