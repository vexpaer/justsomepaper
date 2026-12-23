"""Exact entropy and rank lower-bound audit; no floating-point operations."""
from math import prod
S=10**9
M=2000

def hden(counts):
    assert sum(counts)==M and min(counts)>=0
    return prod(t**t for t in counts if t)
def lower(numer,denom,upper=S-1):
    # Largest t with t^M * denom <= numer.
    l=0;r=upper+1
    while r-l>1:
        m=(l+r)//2
        if m**M*denom<=numer:l=m
        else:r=m
    return l

def recur(L,j,q,diff):
    d=j//2;e=j-d
    # q,diff in units 1/1000; diagonal masses (q-diff)/2000,(q+diff)/2000.
    x=q-diff;y=q+diff;z=2*(1000-q)
    assert min(x,y,z)>=0 and x+y+z==M
    # 2^(2 M min(Hinput,Houtput))
    den=max(hden([x+z//2,y+z//2]),hden([x,z,y]))**2
    numer=M**(2*M)*L[d]**x*L[e]**y*d**(3*x)*e**(3*y)*(d*e)**(3*z//2)*S**z
    return lower(numer,den*j**(3*M))

# Rational initial bounds for C2,C3, verified by integer powers.
L0={2:353553390,3:374154016}
assert (8*L0[2])**2<=8*S*S
assert (3*L0[3])**6<=2*S**6
# Uniform recurrence from previous proof with q=.23, diff=0.
L=L0.copy()
for j in range(4,48):L[j]=recur(L,j,230,0)
cnum=4044;cden=10000
assert all(L[j]*cden>=S*cnum for j in range(24,48))
# (2c)^100 <= c^23 (1-1/48^2)^150.
assert 2**100*cnum**77*48**300 <= cden**77*(48**2-1)**150
print('uniform C24..C47 floor minimum',min(L[j] for j in range(24,48)),'/',S)

# Nonuniform two-part recursion; rounded probabilities recorded explicitly.
opts={4:(227,0),5:(236,100),6:(227,0),7:(236,100),8:(227,0),9:(234,88),10:(227,0),11:(232,74),12:(227,0),13:(231,66),14:(227,0),15:(230,57),16:(227,0),17:(229,46),18:(227,0),19:(229,46),20:(227,0),21:(229,46),22:(227,0),23:(228,32),24:(227,0)}
A=L0.copy()
for j in range(4,25):A[j]=recur(A,j,*opts[j])
print('nonuniform C23, C24',A[23],A[24],'/',S)
# Outer d,e split, all-same eliminated by marginal identity. Uniform orientation:
# alpha=beta=.436, v=.128; first [872,872,256], second [436,436,1128].
# Product C^u (de)^(9/8), exp(M H_min) exactly rational.
entden=max(hden([872,872,256]),hden([436,436,1128]))
N=M**M*cnum**872
D=entden*cden**872
# At a=49 use the weaker de >= (a^2-1)/4; monotonic ratio thereafter.
assert N*(49**2-1)**2250>D*4**2250*49**(2*M)
# At even 48, more than 2305:
assert N*576**2250>D*2305**M
# Special 47: alpha=.422, beta=.450, v=.128; diag marginals .211,.225,.564.
# First and second entropies exact, block products use C23^(.211),C24^(.225).
Eden=max(hden([872,872,256]),hden([422,450,1128]))
N=M**M*A[23]**422*A[24]**450*23**2133*24**2367
D=Eden*S**872
assert N>D*2209**M
assert N*100**M>D*220928**M
# Strict asymptotic improvement over old coefficient: use c0=.4044 exact,
# lower coefficient 380/1000 suffices, compare via 4M powers to avoid radicals.
entden=max(hden([872,872,256]),hden([436,436,1128]))
N=M**M*cnum**872;D=entden*cden**872
assert N**4*1000**(4*M)>D**4*380**(4*M)*2**(9*M)
print('all bounds PASS: a=47 > 2209.28; a=48 >2305; all a>=48 by induction+monotonicity; asymptotic coefficient >.380')
# Improved liminf from q=142/625, H_out > 1.
assert 1250**142*625**483 > 2**625*142**142*483**483
assert 4078**483*2**625<10000**483
N=M**M*4078**872;D=entden*10000**872
assert N**4*10000**(4*M)>D**4*3814**(4*M)*2**(9*M)
print('asymptotic coefficient > .3814, using liminf C >= 2^(-625/483)')

# Independent direct contraction controls on unequal part sizes and both signs.
# Construct the actual sparse tr(A S T), tag coordinate blocks, then compare
# every relevant block against independent rectangular/product tensor formulas.
from collections import defaultdict
from itertools import product
def canon(i,j,eps):
    if i==j and eps==-1:return None,0
    return tuple(sorted((i,j))),1 if i<=j else eps
tests=0
for d in range(2,7):
 for e in range(d,8):
  a=d+e; part=lambda i:0 if i<d else 1
  ranges=[range(d),range(d,a)]
  for eps in [1,-1]:
   actual=defaultdict(dict)
   for i,j,k in product(range(a),repeat=3):
    s,cs=canon(i,j,eps);t,ct=canon(j,k,eps)
    if not cs*ct:continue
    g=(part(k)-part(i),part(i)+part(j),part(j)+part(k))
    key=((k,i),s,t)
    actual[g][key]=actual[g].get(key,0)+cs*ct
   for p,q in [(0,1),(1,0)]:
    # Zero first grade with crossed S and T; keep only the A block on part p.
    cross=actual[(0,1,1)]
    restricted={key:v for key,v in cross.items() if part(key[0][0])==p}
    predicted={}
    for x,y,z in product(ranges[p],ranges[q],ranges[p]):
     s,cs=canon(x,y,eps);t,ct=canon(y,z,eps)
     predicted[((z,x),s,t)]=cs*ct
    assert restricted==predicted and len(restricted)==len(ranges[p])**2*len(ranges[q])
    assert len({abs(z) for z in restricted.values()})==1
    tests+=len(restricted)
    # Repeated i=j, k other; B_p tensored with a single independent pair label.
    for repeated in [0,1]:
     if repeated==0:
      g=(q-p,2*p,1)
      predicted={}
      for x,y,z in product(ranges[p],ranges[p],ranges[q]):
       s,cs=canon(x,y,eps);t,ct=canon(y,z,eps)
       if cs:predicted[((z,x),s,t)]=cs*ct
     else:
      g=(p-q,1,2*p)
      predicted={}
      for x,y,z in product(ranges[q],ranges[p],ranges[p]):
       s,cs=canon(x,y,eps);t,ct=canon(y,z,eps)
       if ct:predicted[((z,x),s,t)]=cs*ct
     assert actual[g]==predicted
     tests+=len(predicted)
print('independent signed contraction coefficient checks',tests)
