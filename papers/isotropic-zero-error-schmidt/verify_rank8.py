from fractions import Fraction as Q
from math import prod,comb,factorial
from itertools import product

K=32
N0=1000
R=Q(49,20)
tail=2*(K+2)*R**(K+1)/factorial(K+1)
assert Q(2)*R/6+R*R/42<1
assert Q(27,20)**7>8
L,U=Q(20794,10000),Q(2083,1000)
log2_lo=2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(10))
log2_hi=log2_lo+Q(2,21*3**21)/Q(8,9)
assert L<3*log2_lo<3*log2_hi<Q(208,100)
a=Q(208,100)
assert a+a*a/(2*N0*(1-a/N0))<U

# Four concrete F2^3 codes, with generator columns 1, ..., 7.
cols=[(0,0,0,0,1,1,1),(0,0,0,0,1,1,2),(0,0,1,0,1,1,2),(0,0,1,1,1,1,1)]
H=[(3,3,1,0),(2,2,2,1),(0,4,0,3),(0,2,4,1)]
for c,h in zip(cols,H):
    w=[sum(c[j-1] for j in range(1,8) if (i&j).bit_count()%2) for i in range(1,8)]
    assert min(w)>0 and max(w)<=4 and tuple(w.count(j) for j in range(1,5))==h
Binv=[[Q(-1,14),Q(3,7),Q(-1,14),Q(-4,7)],
      [Q(17,28),Q(-9,14),Q(3,28),Q(6,7)],
      [Q(-3,28),Q(1,7),Q(-3,28),Q(1,7)],
      [Q(-2,7),Q(3,14),Q(3,14),Q(-2,7)]]
assert [[sum(Binv[i][k]*H[j][k] for k in range(4)) for j in range(4)]for i in range(4)]==[[int(i==j) for j in range(4)]for i in range(4)]

def lohi(cs,M):
    lo=hi=Q(0)
    for c,(a,b) in zip(cs,M):
        if c>=0:lo+=c*a;hi+=c*b
        else:lo+=c*b;hi+=c*a
    return lo-tail,hi+tail

def witness(M):
    # s=sum_{j>=5}p_j, p_5 and p_6 via alternating forward shift expansion.
    def ss(l):return 0 if l<5 else (-1)**(l-5)*((l-5)//2+1)
    def pp(l,k):return 0 if l<k else (-1)**(l-k)*(l-k+1)
    v=[]
    for a,b,c,d in Binv:
        cs=[(a if j==1 else b if j==2 else c if j==3 else d if j==4 else Q(0))
            -(2*a+b)*ss(j)-(c+2*d)*pp(j,5)-d*pp(j,6) for j in range(K+1)]
        # Rational tail bound for each combined certificate. Its linear
        # coefficient is at most (|2a+b|+|c+2d|+|d|)(j+1).
        extra=tail*(abs(2*a+b)+abs(c+2*d)+abs(d))
        lo,hi=lohi(cs,M)
        v.append((lo+tail-extra,hi-tail+extra))
    return v

Bo=1<<35
small=[1,1,1,1]
for n in range(7,N0):
    lo,hi=0,Bo
    T=8*Bo**n
    while lo+1<hi:
        m=(lo+hi)//2
        if (Bo+m)**n<=T:lo=m
        else:hi=m
    r0,r1=Q(lo,Bo),Q(hi,Bo)
    M=[(comb(n,j)*r0**j,comb(n,j)*r1**j) for j in range(K+1)]
    for i,(x,y) in enumerate(witness(M)):
        assert x>0,(n,i,float(x),float(y))
        small[i]=min(small[i],x)
assert all(x>0 for x in small)
print("Rank 8: 993 exact finite cases and a uniform rational tail")
M=[(L**j*prod(Q(N0-i,N0) for i in range(j))/factorial(j),U**j/factorial(j)) for j in range(K+1)]
W=witness(M)
assert all(x>0 for x,_ in W),[(float(x),float(y)) for x,y in W]
assert all(x>0 for x,_ in W)
