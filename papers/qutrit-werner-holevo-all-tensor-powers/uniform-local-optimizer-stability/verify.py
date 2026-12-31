"""Exact local contractions, Hessian multiplicities and stability constants."""
from fractions import Fraction as F
from itertools import product
from math import comb
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    return (-1)**sum(x>y for x,y in ((a,b),(a,c),(b,c)))
def inner(A,B):return sum(x*y for x,y in zip(A,B))
def E(i,j):return tuple(int(a==i and b==j) for a,b in product(range(3),repeat=2))
def add(A,B,k=1):return tuple(x+k*y for x,y in zip(A,B))
I=tuple(int(a==b) for a,b in product(range(3),repeat=2))
def K(A):
    return tuple(F(sum(A[3*i+i] for i in range(3))*int(a==b)-A[3*b+a],2) for a,b in product(range(3),repeat=2))
checks=0
for a,b,c,d in product(range(3),repeat=4):
    assert F(sum(eps(i,a,c)*eps(i,b,d) for i in range(3)),2)==K(E(c,d))[3*a+b]
    checks+=1
basis=[(I,F(1))]
basis += [(add(E(i,i),E(j,j),-1),F(-1,2)) for i,j in ((0,1),)]
basis += [(tuple(1 if i in (0,4) else -2 if i==8 else 0 for i in range(9)),F(-1,2))]
for i in range(3):
    for j in range(i+1,3):
        basis.extend([(add(E(i,j),E(j,i)),F(-1,2)),(add(E(i,j),E(j,i),-1),F(1,2))])
assert len(basis)==9
for i,(A,l) in enumerate(basis):
    assert K(A)==tuple(l*x for x in A)
    for j,(B,_) in enumerate(basis):
        if i!=j:assert inner(A,B)==0
        else: assert inner(A,B)>0
        checks+=1
for m in range(1,21):
    multiplicities=[]
    for j in range(m+1):
        dim=comb(m,j)*8**j
        plus=comb(m,j)*(8**j+(-2)**j)//2
        minus=dim-plus
        assert plus+minus==dim and min(plus,minus)>=0
        s=F(1,2**j)
        if j:
            diag=[F(3,2)-3*s,F(3,2)+3*s]
            channel=[F(1,2)-s*s/(1-s),F(1,2)-s*s/(1+s)]
            if j==1:assert diag==[0,3] and channel==[0,F(1,3)]
            else:assert min(diag)>=F(3,4) and min(channel)>=F(5,12)
            checks+=4
        multiplicities.append(dim)
    assert sum(multiplicities)==9**m
    checks+=1
# Check all tensor-product eigenspace signs explicitly through 4 Bell blocks.
for m in range(1,5):
    cs={}
    for S in product(range(9),repeat=m):
        j=sum(i!=0 for i in S);eig=F(1)
        for i in S:eig*=basis[i][1]
        assert abs(eig)==F(1,2**j)
        cs[j,eig]=cs.get((j,eig),0)+1
        checks+=1
    for j in range(m+1):
        dim=comb(m,j)*8**j;pos=comb(m,j)*(8**j+(-2)**j)//2
        assert cs.get((j,F(1,2**j)),0)==pos
        assert cs.get((j,F(-1,2**j)),0)==dim-pos
# Exact rational endpoint inequalities in the analytic proofs.
assert F(3,4)-F(1,32)-F(1,4)==F(15,32)
assert F(1,8)<=F(3,16)
assert F(49,2304)<F(1,40)
assert F(15,32)*2+F(15,32)**2/8<=1
assert F(15,32)-F(1,10)-F(43,120)-F(15,320)/8>0
assert F(255,256)/2-F(1,16)==F(223,512)
assert F(256,223)*(1+F(1,8))<F(4,3)
assert F(1,3)-F(4,3)/16==F(1,4)
assert F(1,4095)<F(1,63**2)
assert 1-F(1,4095)-F(1,63)>F(49,50)
assert (4*F(49,50)**2-1)/3>F(15,16)
assert F(1,4)+F(3,4*63**2)<F(9,16)**2
assert F(13,16)**2<F(2,3)
assert F(1,2)-F(1,256)/16>F(1,3)
assert 24+12*F(32,15)<50
assert F(1,1023)<F(1,31**2)
assert (4*(1-F(1,1023)-F(1,31))**2-1)/3>F(91,100)
assert F(1,4)+F(3,4*31**2)<F(513,1024)**2
assert (F(513,1024)+F(3,10))**2<F(2,3)
assert (4*(1-F(1,4095)-F(1,63))**2-1)/3>1-F(5,24)**2
assert F(1,4)+F(3,4*63**2)<F(513,1024)**2
assert (F(513,1024)+F(5,24))**2<F(129,256)
assert F(1,2)-F(1,4095)/16>F(127,256)
def matchings(S):
    if not S:
        yield ();return
    i=S[0]
    for j in S[1:]:
        for rest in matchings(tuple(k for k in S if k not in (i,j))):yield ((i,j),)+rest
mchecks=0
for m in range(1,6):
    M=tuple((2*i,2*i+1) for i in range(m))
    canonical=[tuple(x[k//2] for k in range(2*m)) for x in product(range(3),repeat=m)]
    for N in matchings(tuple(range(2*m))):
        # Explicit tensor-basis overlap numerator, independent of cycle count.
        common=sum(all(x[i]==x[j] for i,j in N) for x in canonical)
        groups=[set([i]) for i in range(2*m)]
        for i,j in M+N:
            ui=next(g for g in groups if i in g);uj=next(g for g in groups if j in g)
            if ui is not uj: groups.remove(ui);groups.remove(uj);groups.append(ui|uj)
        assert common==3**len(groups)
        if M!=N:assert F(common,3**m)<=F(1,3)
        mchecks+=1
print('exact contraction/eigenspace/Hessian checks',checks,'strict rational endpoint inequalities',23,'matching overlaps',mchecks,'PASS')
