from fractions import Fraction as Q
from math import comb
def prefix(n,d):
    s=Q(0);a=[]
    for k in range(n+1):
        s+=(-1)**k*comb(n,k)*Q(1,d)**min(k,n-k)
        a.append(s/(2*(1-Q(1,d)))**(n//2))
    return a
def lengths(d):
    return [n for n in range(3,2*d*(d+1)) if n%2 or n<=2*(d*d-1)]
assert max(max(prefix(n,4)[n//2:]) for n in lengths(4))==Q(2,3)
special={14:(12,-96),16:(16,-6720),17:(16,-380),19:(16,-120),21:(20,-4616),23:(20,-2224)}
assert {n for n in lengths(3) if max(prefix(n,3)[n//2:])>=1}==set(special)|{15}
for n,(j,k) in special.items():
    assert sum((-1)**a*comb(j,a)*comb(n-j,b)*3**(n//2-min(a+b,n-a-b)) for a in range(j+1) for b in range(n-j+1))==k<0
p=prefix(15,3)
assert p[10]==p[12]==Q(16767,16384)
assert max(p[i] for i in range(7,16) if i not in (10,12))==Q(4755,16384)
gamma=Q(1,6)+Q(1,5)
g=gamma*p[10]+(1-gamma)*Q(4755,16384)
assert g==Q(45797,81920)<1
print('exact d=4 lengths',len(lengths(4)), 'd=3 lengths',len(lengths(3)), 'nonexistence witnesses',len(special),'n15 normalized cap',g)
epsilon=Q(5,10**9)
def eta(t,r):
    return (3**(2*r)*sum(comb(15-r,j)*8**j for j in range(t-r+1))-1)*epsilon
excess=sum(2*eta(t,r)/(1-eta(t,r)) for t,r in [(5,3),(3,0)])
assert g+excess*(p[10]-Q(4755,16384))+2**15*epsilon/Q(4,3)**7 < Q(3,5)

epsilon=Q(7,10**8)
excess=sum(2*eta(t,r)/(1-eta(t,r)) for t,r in [(5,3),(3,0)])
assert g+excess*(p[10]-Q(4755,16384))+2**15*epsilon/Q(4,3)**7 < 1
