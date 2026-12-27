from math import comb, factorial, isqrt
from fractions import Fraction as Q
from itertools import combinations

class Iv:
    def __init__(self, lo, hi=None):
        den=10**24
        lo,hi=Q(lo),Q(lo if hi is None else hi)
        assert lo<=hi
        self.lo=Q((lo*den).__floor__(),den)
        self.hi=Q((hi*den).__ceil__(),den)
    @staticmethod
    def _v(z):
        return z if isinstance(z,Iv) else Iv(z)
    def __add__(self,b):
        b=self._v(b);return Iv(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return Iv(-self.hi,-self.lo)
    def __sub__(self,b):return self+-self._v(b)
    def __rsub__(self,b):return self._v(b)+-self
    def __mul__(self,b):
        b=self._v(b);z=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return Iv(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=self._v(b);assert not b.lo<=0<=b.hi
        return self*Iv(1/b.hi,1/b.lo)

def eo(n,r):
    w,z=(1+r)**n,(1-r)**n
    return (w+z)/2-1,(w-z)/2

def gt(n,r):
    e,o=eo(n,r)
    return e>=Q(5,2) and o*o>48*(3-e)*(e-2)
def box(n):
    import math
    a,b=0.0, 7**(1/n)-1+1e-8
    for _ in range(47):
        t=(a+b)/2
        z,w=math.exp(n*math.log1p(t)),math.exp(n*math.log1p(-t))
        e,o=(z+w)/2-1,(z-w)/2
        if e>=2.5 and o*o>48*(3-e)*(e-2):
            b=t
        else:
            a=t
    w=2**34
    k=math.floor((a+b)/2*w)
    lo,hi=Q(k-2,w),Q(k+3,w)
    assert not gt(n,lo) and gt(n,hi)
    le,lv=eo(n,lo);ue,uv=eo(n,hi)
    assert Q(5,2)<le<ue<Q(18,7)
    return Iv(lo,hi),Iv(3-ue,3-le),Iv(lv/12,uv/12)

# Named parity-ordered seed supports. The first 3 entries are even,
# the last 4 odd. The two six-coordinate simplexes share four seeds.
Z=(0,20,24,4,8,16,28)
S5=[Z,(0,24,30,8,16,26,28),(0,29,30,14,16,28,31),(0,29,30,13,14,16,19)]
A=(45,46,51,32,52,56,31)
B=(24,45,51,32,62,11,21)
B2=(29,30,34,32,25,28,31)
C=(0,33,34,61,62,28,31)
D=(29,46,48,32,62,13,19)
S6a=[Z,A,B,C,D]
S6b=[Z,A,B2,C,D]
def profile(s,c,d,e,dim):
    assert len(set(s))==7 and max(s)<2**dim
    assert all(x.bit_count()%2==int(i>=3) for i,x in enumerate(s))
    v=[Iv(1)]+[Iv(0) for _ in range(dim-2)]
    for i,j in combinations(range(7),2):
        k=(s[i]^s[j]).bit_count()
        if k>=3:
            v[k-2]=v[k-2]+(e if j<3 else d if i>=3 else c)
    return v
for j in range(7,11):
    near=(0,1,4,5,6,7)
    extra=((2**(j-3)-1)<<3)|(7 if j%2 else 0)
    assert extra.bit_count()%2==1 and extra<2**j
    got=sorted((i^extra).bit_count() for i in near)
    assert got==[j-3,j-2,j-2,j-1,j-1,j]
    assert sum((i^k).bit_count()==3 for i,k in combinations(near,2))==2
# Descending high-tail steps are safe j>=7 by binomial ratios.
assert (1+Q(231,600))**6>7
assert Q(231,200)**2>Q(4,3)
t=Q(231,100)
assert 2*Q(231,200)*t/7+2*t*t/56+Q(231,200)*t**3/504<1
assert (1+Q(12,25))**5>7
# Root existence for n=5: explicit r with E just above 5/2 but g negative.
r0=Q(4742,10000)
e,o=eo(5,r0)
assert e>Q(5,2) and o*o<48*(3-e)*(e-2)

# Asymptotic uniform enclosure for n>=1800.
N=1800
tlo,thi=Q(1945909,1000000),Q(1946963,1000000)
assert (1+thi/N)**N>7
assert sum(tlo**j/factorial(j) for j in range(31))+tlo**31/factorial(31)/(1-tlo/32)<7-Q(3,N**2)
assert thi**2/Q(69,10)<Q(6,10)
assert Q(16,2)*Q(6,10)**2<3
J=16
tt=Q(12,5) # tail bound used also for all finite n

def solve(M,target):
    n=len(target)
    A=[list(row)+[rhs] for row,rhs in zip(M,target)]
    for i in range(n):
        j=next((j for j in range(i,n) if not A[j][i].lo<=0<=A[j][i].hi),None)
        if j is None:return None
        A[i],A[j]=A[j],A[i]
        A[i]=[x/A[i][i] for x in A[i]]
        for k in range(n):
            if k==i:continue
            z=A[k][i]
            A[k]=[x-z*y for x,y in zip(A[k],A[i])]
    return [row[-1] for row in A]

def replay(n):
    if n is not None:
        r,p,c=box(n)
        m=[Iv(comb(n,j)*r.lo**j,comb(n,j)*r.hi**j) if j<=n else Iv(0) for j in range(1,J+4)]
    else:
        p=Iv(Q(3,7),Q(3,7)+Q(1,3000))
        c=Iv(Q(2,7),Q(2,7)+Q(1,3000)/12)
        m=[Iv(comb(N,j)*(tlo/N)**j,thi**j/factorial(j)) for j in range(1,J+4)]
    d=(1-p)/2;e=2*p/3
    q=[Iv(0)]*(J+4)
    for j in range(J+1,J+4):
        if n is None or j<=n:
            q[j]=Iv(0,4*m[j-1].hi)
    tail=4*tt**(J+1)/factorial(J+1)/(1-tt/(J+2)) if n is None or n>J else 0
    W=Iv(1-tail,1)
    for j in range(J,6,-1):
        if n is not None and j>n:continue
        hi=c if j%2 else d
        cur=m[j-1]-2*hi*q[j+1]-2*hi*q[j+2]-hi*q[j+3]
        v=cur/hi
        q[j]=Iv(max(0,v.lo),v.hi)
        W=W-q[j]
    low3=m[2]-2*c*(1-W)
    low4=m[3]-d*q[7]
    low5=m[4]-2*c*q[7]-c*q[8]
    low6=m[5]-2*d*q[7]-2*d*q[8]-d*q[9]
    target=[W,low3,low4,low5,low6]
    if n==5:
        target=target[:-1]
        choices=[S5]
    else:
        choices=[S6a,S6b]
    out=[]
    for i,ss in enumerate(choices):
        M=list(zip(*(profile(s,c,d,e,5 if n==5 else 6) for s in ss)))
        ans=solve(M,target)
        if ans is not None and all(x.lo>0 for x in ans):out.append((i,min(float(x.lo) for x in ans)))
    assert out,n
    return out[0]

if __name__=='__main__':
    print("uniform n>=1800", replay(None))
    for n in range(5,N):
        a,b=replay(n)
        if n==5 or n%100==0:print(n,a,b,flush=True)
    print("All exact finite rank-seven mixtures pass.")

