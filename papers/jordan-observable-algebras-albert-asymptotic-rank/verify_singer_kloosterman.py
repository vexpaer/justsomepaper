"""Exact quotient character-sum identity checks. Deligne's bound is analytic,
not proved by the finite checks below. No floating-point operations."""
from itertools import product
from math import isqrt
def field(p,e):
    def poly_rem(a,b):
        a=list(a)
        while len(a)>=len(b):
            c=a[-1]*pow(b[-1],-1,p)%p; off=len(a)-len(b)
            for j,d in enumerate(b):a[off+j]=(a[off+j]-c*d)%p
            while a and not a[-1]:a.pop()
        return a
    divisors=[[*a,1] for r in range(1,e//2+1) for a in product(range(p),repeat=r)]
    mod=next([*a,1] for a in product(range(p),repeat=e) if a[0] and all(poly_rem([*a,1],b) for b in divisors))
    pe=p**e
    def decode(a):return [(a//p**i)%p for i in range(e)]
    def encode(a):return sum(x*p**i for i,x in enumerate(a))
    def add(a,b):return encode([(x+y)%p for x,y in zip(decode(a),decode(b))])
    def mul(a,b):
        aa,bb=decode(a),decode(b);v=[0]*(2*e-1)
        for i,x in enumerate(aa):
            for j,y in enumerate(bb):v[i+j]=(v[i+j]+x*y)%p
        return encode(poly_rem(v,mod))
    def exp(a,n):
        v=1
        while n:
            if n%2:v=mul(v,a)
            n//=2;a=mul(a,a)
        return v
    factors=[i for i in range(2,pe) if (pe-1)%i==0 and all(i%j for j in range(2,isqrt(i)+1))]
    g=next(a for a in range(2,pe) if all(exp(a,(pe-1)//l)!=1 for l in factors)) if pe>2 else 1
    return add,mul,exp,g
def conv(a,b):
    N=len(a);c=[0]*N
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[(i+j)%N]+=x*y
    return c
def check(p,f,R):
    q=p**f;N=q*q+q+1
    add,mul,powf,g=field(p,3*f)
    powers=[1]
    for i in range(q**3-2):powers.append(mul(powers[-1],g))
    assert len(set(powers))==q**3-1 and mul(powers[-1],g)==1
    def trace(a,size,r):
        t=0
        for j in range(r): t=add(t,powf(a,size**j))
        return t
    D=[int(trace(powers[i],q,3)==0) for i in range(N)]
    assert sum(D)==q+1
    assert [sum(D[j]*D[(j+d)%N] for j in range(N)) for d in range(1,N)]==[1]*(N-1)
    # Direct additive-character sum on each F_q^* orbit, evaluated by
    # absolute-trace counts; the nonzero prime roots sum to -1.
    B=[]
    for i in range(N):
        counts=[0]*p
        for j in range(q-1):
            z=trace(powers[i+j*N],p,3*f)
            assert 0<=z<p;counts[z]+=1
        assert len(set(counts[1:]))==1
        B.append(counts[0]-counts[1])
    assert B==[q*d-1 for d in D]
    # Sum of r-fold Kloosterman over a quotient coset is convolution of B.
    # The equality below removes the trivial Gauss coefficient (-1)^r/N.
    a=[1]+[0]*(N-1);b=a[:];checks=0
    for r in range(1,R+1):
        a=conv(a,D);b=conv(b,B)
        for j in range(N):
            assert q**r*(N*a[j]-(q+1)**r)==N*b[j]-(-1)**r
            # Exact integer check of a slightly relaxed analytic bound.
            # |N*a - k^r|^2 <= (r+1)^2*N^2*q^(r-1).
            assert (N*a[j]-(q+1)**r)**2<=(r+1)**2*N*N*q**(r-1)
            checks+=1
    print('q',q,'r<=',R,'quotient identities',checks,'PASS')
    return checks
if __name__=='__main__':
    total=sum(check(p,f,14) for p,f in [(2,1),(3,1),(2,2),(5,1),(3,2),(2,3)])
    print(total,'exact hyper-Kloosterman quotient/convolution checks')
