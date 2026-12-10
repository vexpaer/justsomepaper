"""Exact modular obstructions for every bank in the manuscript; selected replays."""
from fractions import Fraction as F
from itertools import pairwise
from functools import lru_cache
from hashlib import sha256

@lru_cache(maxsize=None)
def row_bounds(j,x):
    w=F(3**j,2**((8*j)//5))
    while w<x: w*=2
    while w/2>=x: w/=2
    return w

def trim(c,L,U):
    # The algorithm uses the first efficient trim row, or a terminal row.
    assert 3<c<4 and L<=U<c*L/2
    delta=4-c
    oldU=U
    coins=[]
    types=[]
    for j in range(15000):
        b=row_bounds(j,L)
        if (b>c*U/2 and b<2*L):
            coins.append(2*b)
            types.append("stop")
            return coins,types
        if (c*U/4<b<U and b<=(1-delta/32)*U):
            coins.append(b)
            types.append("trim")
            U=b
        else:
            w=row_bounds(j,U)
            coins.append(w)
            types.append("wait")
    raise AssertionError((c,L,oldU,U,len(coins)))

def power_mod(x,m):
    return x.numerator*pow(x.denominator,-1,m)%m

def samples(c,j,L,U):
    # Enumerate all open cells and all walls, with genuinely strict comparisons
    # for the right endpoint excluded only after the trim.
    walls={L,U}
    w=row_bounds(j,L)/2
    while w<=c*U:
        if L<w<U: walls.add(w)
        if L<w/c<U: walls.add(w/c)
        w*=2
    s=sorted(walls)
    return s+[(x+y)/2 for x,y in pairwise(s)]

def independent_local(c,L,U,coins,types):
    alive=U
    for j,(w,key) in enumerate(zip(coins,types)):
        for x in samples(c,j,L,alive):
            b=row_bounds(j,x)
            possibles=[]
            terms=[]
            while b<=c*x:
                terms.append(b)
                b*=2
            for mask in range(1<<len(terms)):
                val=sum((a for i,a in enumerate(terms) if mask>>i&1),F(0))
                if power_mod((val-w)/(3**j),3)==0: possibles.append(val)
            wanted = key=="wait" or (key=="trim" and x<=w)
            assert possibles==([w] if wanted else []),(j,x,w,key,possibles)
        if key=="trim": alive=w
        if key=="stop": return
    assert False

def global_absolute(c,L,U,coins):
    # Independent replay directly with arithmetic residue intervals, no use
    # of trim decisions or common prefix structure. This is for a smaller bank.
    h=len(coins)
    xs=sorted(set(x for j in range(h) for x in samples(c,j,L,U)))
    # All transition walls are in this set; add midpoints between all samples.
    xs += [(l+r)/2 for l,r in pairwise(xs)]
    denom=2**(2*h+8)
    target=int(sum(coins)*denom)
    for x in xs:
        prev=row_bounds(0,x)
        lower=0; width=1; m=1
        for j in range(h):
            low=row_bounds(j,x)
            unit=int(low*denom)
            rad=int(prev/low) if j else 1
            radix4=4 if 2*low<=c*x else 2
            targetdiff=(target-lower)//m
            assert (target-lower)%m==0 and unit%m==0
            z=(targetdiff*pow(unit//m,-1,3))%3
            n=rad*(width-1)+radix4
            if z>=n: break
            width=1+(n-1-z)//3
            lower+=z*unit
            prev=low
            m*=3
        else:
            raise AssertionError(("phase survived",c,x,h))
    return len(xs)

def run(c,t):
    L=t/(c-2)
    U=t
    # Enlarge the entire target bank slightly, not just a sample point.
    pad=(4-c)/64
    L*=1-pad
    U*=1+pad
    coins,types=trim(c,L,U)
    independent_local(c,L,U,coins,types)
    h=len(coins)
    residue=power_mod(sum(coins),3**h)
    signature=sha256(str(residue).encode()).hexdigest()
    print("C",c,"target",t,"height",h,"trims",types.count("trim"),"residue SHA256",signature,flush=True)
    return c,L,U,coins

def general_replay(p,q,c):
    P=q
    while P<=p: P*=q
    r=P-p
    assert q*r<p
    H=1
    while H*q<=r: H*=q
    gamma=1+2*(c-p)/F(p-1)
    L=1/gamma
    U=F(1)
    assert U/L<min(q,c/(q*H))
    trims=0
    carry=F(0)
    m=1
    row=F(1)
    for j in range(5000):
        b=row
        while b<L: b*=q
        while b/q>=L: b/=q
        row=p*b
        W=b
        while W<U: W*=q
        if b>c*U/(P//q) and b<q*L:
            requested=(P//q)*b
            action="stop"
        elif b<U and b*b*P>c*U*U:
            requested=r*b
            action="trim"
        else:
            requested=r*W
            action="wait"
        walls={L,U}
        term=b/q
        while term<=c*U:
            if L<term<U: walls.add(term)
            if L<term/c<U: walls.add(term/c)
            term*=q
        walls=sorted(walls)
        for x in walls+[(a+b_)/2 for a,b_ in pairwise(walls)]:
            least=b
            while least<x: least*=q
            Q=1; edge=least
            while edge<=c*x: Q*=q;edge*=q
            tested=[i*least for i in range(Q)
                    if power_mod((i*least-requested)/m,p)==0]
            keep=(action=="wait" or (action=="trim" and x<=b))
            assert tested==([requested] if keep else [])
        carry+=requested
        m*=p
        if action=="trim": U=b;trims+=1
        if action=="stop":
            check=sha256(str(power_mod(carry,m)).encode()).hexdigest()
            print("Bases",p,q,"C",c,"height",j+1,"trims",trims,
                  "residue SHA256",check,flush=True)
            return
    raise AssertionError("unexpectedly late general example")

if __name__=="__main__":
    replay=run(F(15,4),F(1))
    print("Independent full phase sweep",global_absolute(*replay),"samples",flush=True)
    run(F(2**21,3**12),F(1))
    for args in ((7,2,F(31,4)),(7,3,F(17,2)),(13,4,F(15))):
        general_replay(*args)
