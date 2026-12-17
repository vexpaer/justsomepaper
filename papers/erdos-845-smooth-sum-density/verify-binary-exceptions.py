#!/usr/bin/env python3
"""Exact proof replay for the remaining binary-base density-one thresholds."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import pairwise

# c is the root in (2,3) of 2 c^2 - 3 c = 128/27.  No float is used.
@total_ordering
@dataclass(frozen=True, eq=False)
class K:
    a: F = F(0)
    b: F = F(0)
    def __post_init__(self):
        object.__setattr__(self,'a',F(self.a))
        object.__setattr__(self,'b',F(self.b))
    @staticmethod
    def cast(x): return x if isinstance(x,K) else K(x)
    def __add__(x,y):
        y=K.cast(y); return K(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x): return K(-x.a,-x.b)
    def __sub__(x,y): return x+-K.cast(y)
    def __rsub__(x,y): return K.cast(y)+-x
    def __mul__(x,y):
        y=K.cast(y); u=x.b*y.b
        return K(x.a*y.a+F(64,27)*u,x.a*y.b+x.b*y.a+F(3,2)*u)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=K.cast(y)
        z=K(y.a+F(3,2)*y.b,-y.b)
        n=y*z
        assert n.b==0 and n.a
        w=x*z
        return K(w.a/n.a,w.b/n.a)
    def __rtruediv__(x,y): return K.cast(y)/x
    def __eq__(x,y):
        y=K.cast(y); return x.a==y.a and x.b==y.b
    def __hash__(x): return hash(x.a) if not x.b else hash((x.a,x.b))
    def sign(x):
        if not x.b: return (x.a>0)-(x.a<0)
        t=-x.a/x.b
        if t <= 2: z=1
        elif t >=3: z=-1
        else:
            u=2*t*t-3*t-F(128,27)
            assert u
            z=1 if u<0 else -1
        return z if x.b>0 else -z
    def __lt__(x,y): return (x-K.cast(y)).sign()<0

C=K(0,1)
G=2*C-3
assert C*G==F(128,27)

def coin(j,e):
    return F(2**j)*(F(3**e) if e>=0 else F(1,3**(-e)))

def cells(h,x0,x1):
    # For these phases 1/3<=x<=3 and Cx<9. Even at the
    # highest row j=h, lower exponents give weights below 1/3.
    assert K(F(1,3))<=x0<x1<=3 and C*x1<9
    cuts={K.cast(x0),K.cast(x1)}
    for j in range(h+1):
        for e in range(-h-3,3):
            w=coin(j,e)
            for x in (K(w),w/C):
                if x0<x<x1: cuts.add(x)
    return sorted(cuts)

def values(x,h,closed):
    rows=[]
    for j in range(h+1):
        e=0
        while coin(j,e)<x: e+=1
        while x<=coin(j,e-1): e-=1
        w=coin(j,e)
        rows.append((e,w<=C*x if closed else w<C*x))
    return rows

def bounds(A,B,r,j,M,full):
    B+=2*M if full else 0
    # M/2^j is odd, so only the next binary digit matters.
    return A+(((r-A)>>j)&1)*M, B-(((B-r)>>j)&1)*M

def locks(x,h):
    rows=values(x,h,False)
    spans=[(0,0)]
    lock=[False]
    for j in range(h):
        e,full=rows[j]
        m=1<<j
        M=m*3**(h+3+e)
        wrap=rows[j+1][0]<e
        nxt=[None]*(2*m)
        new=lock*2
        for r in range(2*m):
            s=spans[r%m]
            if s is None: continue
            A,B=bounds(*s,r,j,M,full)
            if A<=B:
                nxt[r]=(A,B)
                if wrap and B-A>=4*M: new[r]=True
        spans,lock=nxt,new
    # The prefix weights were scaled by 3^(h+3), an odd unit.
    return sum(1<<r for r,b in enumerate(lock) if b)

def lower_test(x,h,r):
    A=B=0
    rho=r*3**(h+3)
    for j,(e,full) in enumerate(values(x,h,True)[:h]):
        M=(1<<j)*3**(h+3+e)
        A,B=bounds(A,B,rho,j,M,full)
        if A>B: return j+1
    return None

def independent_absent(x,h,r):
    # Direct cyclic sumset support, independent of endpoint rounding.
    M=1<<h
    mask=(1<<M)-1
    present=1
    for j,(e,full) in enumerate(values(x,h,True)[:h]):
        if not full: continue
        old=present
        w=(1<<j)*pow(3,e,M)%M
        for d in (1,2):
            k=d*w%M
            present |= ((old<<k)&mask)|(old>>(M-k))
    return ((present>>r)&1)==0

def theorem_q3():
    h=12
    xc=cells(h,1/G,K(3))
    xcells=[(l,G*r,locks((l+r)/2,h)) for l,r in pairwise(xc)]
    tc=sorted({K(1),K(3)} | {v for l,r,_ in xcells for v in (l,r) if 1<v<3})
    for a,b in pairwise(tc):
        m=(a+b)/2
        mask=0
        for l,r,S in xcells:
            if l<m<r: mask|=S
        assert mask==(1<<(1<<h))-1
    depth,r=18,59943
    t0=G*F(2,3)
    assert t0==F(256,81)/C
    xc2=cells(depth,K(F(2,3)),t0)
    tests=xc2[1:-1]+[(a+b)/2 for a,b in pairwise(xc2)]
    dead=[lower_test(x,depth,r) for x in tests]
    assert all(j is not None for j in dead)
    assert all(independent_absent(x,depth,r) for x in tests)
    print(f"q=3 upper: {len(xcells)} open phase cells and {len(tc)-1} open target cells; all 4096 residues")
    print(f"q=3 lower: residue {r} mod 2^{depth} dies in all {len(tests)} phase cases, latest row depth {max(dead)}")

def theorem_q7():
    # Bound the exact root of C(2C-3)=8 and check all strict
    # inequalities used for the one-sided deterministic phase neighborhoods.
    l,u=F(577,200),F(2887,1000)
    assert l*(2*l-3)<8<u*(2*u-3)
    assert F(8,3)<l<u<F(49,16)
    a,s=F(7,4),F(8,7)
    assert s*s<l/2 and a/(l/2)<s*s
    assert 1<l/2 and s*u/2<a<s*s*l/2
    assert s*s*u/2<2
    assert a<7*l/8<7*u/8<F(7,2)
    assert all((d+4*pow(7,-1,32)*e)%32 !=7
               for d in range(7) for e in range(7))
    print("q=7: exact inequalities and the residue 7 mod 32 obstruction checked")

def theorem_q15():
    l,u=F(179,50),F(18,5)
    assert l*(2*l-3)<15<u*(2*u-3)
    assert F(225,64)<l<u<F(15,4) and l>3
    a,s=F(15,8),F(16,15)
    assert s*s<l/2 and a/(l/2)<s*s
    print("q=15: exact two-short and two-good-long inequalities checked")

if __name__=='__main__':
    theorem_q3()
    theorem_q7()
    theorem_q15()
