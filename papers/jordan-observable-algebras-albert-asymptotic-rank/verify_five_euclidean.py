"""Replay the full five-point Euclidean lower-bound certificate.

Pure standard-library integer arithmetic.  The data consists of two
closed-box subdivision trees and outward-safe rational duals.  Run
this file from any directory, with its data next to it.
"""
from itertools import combinations
from math import isqrt
from pathlib import Path
import gzip
import itertools

S = 10**12
S2 = S * S
L_HI = 2802517076889
DUAL_DEN = 10**9

def const(x):
    return (S*x, S*x)

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b]
    return (min(v)//S,-((-max(v))//S))
def div(a,b):
    assert b[0]>0
    return mul(a,(S2//b[1],-((-S2)//b[0])))
def sq(a):
    u,v=a
    lo=0 if u<=0<=v else min(u*u,v*v)
    return (lo//S,-((-max(u*u,v*v))//S))
def root(a):
    if a[1]<0: raise ValueError("outside domain")
    return (isqrt(max(0,a[0])*S),isqrt(max(0,a[1])*S)+1)

def addv(u,v): return tuple(add(x,y) for x,y in zip(u,v))
def negv(u): return tuple(neg(x) for x in u)
def subv(u,v): return addv(u,negv(v))
def dot(u,v): return add(mul(u[0],v[0]),mul(u[1],v[1]))
def scale(a,v): return tuple(mul(a,x) for x in v)

PAIRS=list(itertools.combinations(range(5),2))
MATCH=[(i,j) for i,(a,b) in enumerate(PAIRS) for j,(c,d) in enumerate(PAIRS) if i<j and len({a,b,c,d})==4]

def directions(p,r,sgn):
    rr=sq(r)
    cos=div(sub(const(1),rr),add(const(1),rr))
    if sgn<0: cos=neg(cos)
    sin=div(mul(const(2),r),add(const(1),rr))
    if mul(mul(const(2),p),cos)[0]>S:
        return None # q<p throughout
    pp=sq(p)
    qq=add(add(const(1),pp),neg(mul(mul(const(2),p),cos)))
    if qq[0]>4*S or qq[1]<S//4:
        return None
    # Every feasible point has 1/2<=q<=2 by p<=q and 1<=p+q.
    q=root((max(S//4,qq[0]),min(4*S,qq[1])))
    q=(max(S//2,q[0]),min(2*S,q[1]))
    e=(cos,sin)
    v=subv((const(1),const(0)),scale(p,e))
    halfFirst=scale(mul(p,(S//2,S//2)),e)
    halfSecond=scale((S//2,S//2),v)
    jFirst=scale(root(sub(const(1),div(pp,const(4)))),(neg(e[1]),e[0]))
    jSecond=scale(div(root(sub(const(1),div(sq(q),const(4)))),q),(neg(v[1]),v[0]))
    return [addv(halfFirst,jFirst),subv(halfFirst,jFirst),addv(halfSecond,jSecond),subv(halfSecond,jSecond),(const(-1),const(0))]

def near(d):
    short=set()
    for n,(i,j) in enumerate(PAIRS):
        u,v=subv(d[i],d[j])
        if add(sq(u),sq(v))[1]<=S//10000: short.add(n)
    return any(i in short and j in short for i,j in MATCH)

def dual(d,raw):
    if len(raw)!=10 or any(len(v)!=2 or not all(type(x) is int for x in v) or sum(x*x for x in v)>DUAL_DEN**2 for v in raw):
        return False
    out=[const(0)]*5
    for (i,j),v in zip(PAIRS,raw):
        g=tuple((S//DUAL_DEN*x,)*2 for x in v)
        out[i]=add(out[i],dot(g,d[i]))
        out[j]=sub(out[j],dot(g,d[j]))
    return all(x[0]>L_HI for x in out)

def split(box,axis):
    P,R=box
    a,b=box[axis]
    m=(a+b)//2
    assert a<m<b
    if axis==0:return ((a,m),R),((m,b),R)
    return (P,(a,m)),(P,(m,b))

BOX=((0,2*S),(0,S))

def payload(path):
    def exactly(f, n):
        a = f.read(n)
        if len(a) != n:
            raise ValueError("truncated certificate")
        return a
    with gzip.open(path, "rb") as f:
        if exactly(f, 11) != b"MEDIANFIVE1":
            raise ValueError("unknown certificate format")
        frames = []
        for _ in range(21):
            n = int.from_bytes(exactly(f, 4), "little")
            if n > 2_000_000:
                raise ValueError("oversized stream")
            frames.append(iter(exactly(f, n)))
        if f.read(1):
            raise ValueError("trailing certificate data")
    return frames

def varint(stream):
    n = 0
    for shift in range(0, 42, 7):
        b = next(stream)
        n |= (b & 127) << shift
        if b < 128:
            return -(n // 2) - 1 if n % 2 else n // 2
    raise ValueError("oversized certificate coordinate delta")

def verify():
    assert isqrt(15*S2)+1+isqrt(3*S2)+1 <= 2*L_HI
    frames = payload(Path(__file__).with_name("five_euclidean_cert.bin.gz"))
    counts = [0, 0, 0]
    depth_max = 0
    last = [0]*20
    for sign in (1, -1):
        todo = [(BOX, 0)]
        while todo:
            box, depth = todo.pop()
            depth_max = max(depth_max, depth)
            flag = next(frames[0])
            if flag in (2, 3):
                a, b = split(box, flag - 2)
                todo.extend(((b, depth+1), (a, depth+1)))
                continue
            d = directions(*box, sign)
            if flag == 0:
                assert d is None, box
            elif flag == 1:
                assert d is not None and near(d), box
            elif flag == 4:
                for i in range(20):
                    last[i] += varint(frames[i+1])
                assert d is not None and dual(d, list(zip(last[::2],last[1::2]))), box
            else:
                raise ValueError("bad certificate tag")
            counts[(0, 1, 4).index(flag)] += 1
    assert all(next(it, None) is None for it in frames)
    print(f"Verified both closed boxes: {counts[0]} empty, {counts[1]} local, "
          f"{counts[2]} radial dual leaves; maximum depth {depth_max}.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled; do not use python -O.")
    verify()
