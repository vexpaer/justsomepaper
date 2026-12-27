#!/usr/bin/env python3
"""Directed exact replay for the fixed-reference dual and equal-marginal gain."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import comb, prod
from verify_nonproduct_policy import val, POLICY, symkey
from verify_outer_tilt import K, FACTORS, COUNTS
from verify_shape_conditioned import SCALE, add, sub, ratio, log2, averaged, ceildiv, fmt, above, shapes, key

DEN=10**23
DELTA=(0,0,-13791799078759220,-145869161109628525,-587301960673927541,
    -1067985519876451939,-546644152614358268,1209037577904735928,
    1152555015448389565,13791799078759220,145869161109628525,
    359972081785822718,323164849585798091,-217073220357029991,
    -370665925489919317,-268850544791818466,227329878888104823,
    744820670290653848,373702773831727339,-586482446428417633,
    -806084853256393933,-312693264244648572,390014599139660920,
    -251889205986398978,-941280876489217962,-545782706770552941,
    -288893756359348769,230982202146932623,489128853814566004,
    1290919930502092451)
FIBRE_FACTORS=(10000000000000000000,10000000000000000000,8429808042319056506,
    6926210926690133528,5593963351046469944,4473005119421616201,
    3560874000247403614,2835068866945350676,2266420615762825245,
    1826367664827401054,1490442361033223572,1238820319711753863,
    1057132151902362580,937162751106261943,878397843701844914,
    892786003795531569,1124839879233514353)


def lfrac(x):
    return log2(x.numerator,x.denominator)

def pow2_bounds(b):
    # Monotone inversion of the exact directed log on a fixed dyadic grid.
    D=1<<72
    lo,hi=D//2,4*D
    assert log2(lo,D)[1] <= b[0] and log2(hi,D)[0] >= b[1]
    l,h=lo,hi
    while h-l>1:
        m=(l+h)//2
        if log2(m,D)[1] <= b[0]: l=m
        else: h=m
    lower=l
    l,h=lo,hi
    while h-l>1:
        m=(l+h)//2
        if log2(m,D)[0] >= b[1]: h=m
        else: l=m
    return Fraction(lower,D),Fraction(h,D)

def icbrt(n):
    lo,hi=0,1<<((n.bit_length()+2)//3)
    if hi**3<=n: hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if m**3<=n: lo=m
        else: hi=m
    return lo

@lru_cache(None)
def slope(x):
    s=sum(x)
    if x[0]==0:
        l,h=log2(comb(s,x[1]))
        return l//3,ceildiv(h,3)
    r,ws,_=POLICY[key(x)]
    orbits={}
    acc=[]
    for i in range(min(x[0],r)+1):
        for j in range(max(0,r-i-x[2]),min(x[1],r-i)+1):
            u=i,j,r-i-j
            z=symkey(x,u,r)
            if z not in orbits:orbits[z]=len(orbits)
            q=ws[orbits[z]]
            v=tuple(sorted(a-b for a,b in zip(x,u)))
            acc.append((q,add(slope(tuple(sorted(u))),slope(v))))
    assert len(orbits)==len(ws)
    return averaged(acc,sum(q for q,_ in acc))

def circuit(extra):
    poly={(0,0,0):1}
    for a,b in [(0,1),(1,2),(2,0)]*2:
        out={}
        for x,w in poly.items():
            for i,v in ((a,1),(b,-1)):
                y=list(x);y[i]+=1;y=tuple(y)
                out[y]=out.get(y,0)+v*w
        poly=out
    out={}
    for x,w in poly.items():
        for y in set(permutations(extra)):
            z=tuple(a+b for a,b in zip(x,y))
            out[z]=out.get(z,0)+w
    out={x:w for x,w in out.items() if w}
    assert all(sum(x)==K for x in out)
    assert all(sum(w for x,w in out.items() if x[i]==j)==0
               for i in range(3) for j in range(K+1))
    assert all(out.get(p)==w for x,w in out.items() for p in permutations(x))
    B=averaged([(w,val(tuple(sorted(x)))[::1 if w>0 else -1]) for x,w in out.items()],1)
    D=averaged([(w,slope(tuple(sorted(x)))[::1 if w>0 else -1]) for x,w in out.items()],1)
    return B,D

def times(x,y):
    p=[a*b for a in x for b in y]
    return min(p)//SCALE,ceildiv(max(p),SCALE)

def check_nonadditivity():
    v1,d1=circuit((0,4,6))
    v2,d2=circuit((3,3,4))
    det=sub(times(v1,d2),times(v2,d1))
    assert -47362*SCALE < det[0]*10**9 <= det[1]*10**9 < -47361*SCALE
    print('two-circuit affine contrast determinant',fmt(det))


def cert():
    O=list(shapes(K))
    assert len(O)==len(DELTA)==len(COUNTS)
    # We aggregate masses by permutation orbits, not per labelled triple.
    mult=[1 if a==c else 3 if a==b or b==c else 6 for a,b,c in O]
    p=[g*comb(K,a)*comb(K-a,b) for g,(a,b,c) in zip(mult,O)]
    r=[u*prod(FACTORS[i] for i in x) for u,x in zip(p,O)]
    q=[g*c for g,c in zip(mult,COUNTS)]
    P,R,Q=sum(p),sum(r),sum(q)
    assert P==3**K and sum(DELTA)==0
    def marginal(m):
        M=[0]*(K+1)
        for v,x in zip(m,O):
            for i in x: M[i]+=v
        return M
    assert marginal(DELTA)==[0]*(K+1)
    p1,q1=marginal(p),marginal(q)
    assert p1 == [3*comb(K,i)*2**(K-i) for i in range(K+1)]
    B=[val(x) for x in O]
    gain=averaged([(v,(l,h) if v>=0 else (h,l)) for v,(l,h) in zip(DELTA,B)],DEN)
    # Preserve the exact common marginal of R.
    qfixed=[v*DEN+d*R for v,d in zip(r,DELTA)]
    T=R*DEN
    assert all(x>0 for x in qfixed) and sum(qfixed)==T
    assert marginal(qfixed)==[DEN*x for x in marginal(r)]
    penalty=averaged([(x,log2(x,den*DEN)) for x,den in zip(qfixed,r)],T)
    improvement=sub(gain,penalty)
    above(improvement,303,10**9)
    print('fixed-marginal exact improvement (bits per block)',fmt(improvement))

    powers=[pow2_bounds(bonus) for bonus in B]
    log_in=[Fraction(0),Fraction(0)]
    for x,rr,(l,h) in zip(O,r,powers):
        fac=Fraction(rr,R)*prod(FIBRE_FACTORS[i] for i in x)
        log_in[0]+=fac*l
        log_in[1]+=fac*h
    fibre_normalizer=(lfrac(log_in[0])[0],lfrac(log_in[1])[1])
    fibre_multiplier=averaged(
        [(rr,log2(w)) for rr,w in zip(marginal(r),FIBRE_FACTORS)],R)
    fibre_upper=sub(sub(fibre_normalizer,fibre_multiplier),averaged(list(zip(r,B)),R))
    assert fibre_upper[1]>=improvement[0]
    assert (fibre_upper[1]-improvement[0])*10**20<SCALE
    assert fibre_upper[1]*10**10 < 3033*SCALE
    print('fixed-marginal gain dual upper enclosure',fmt(fibre_upper))

    # Evaluate any positive dual point; the rounded roots are not a proof of convergence.
    S=10**18
    w=[Fraction(icbrt(x*P*S**3//(y*Q)),S) for x,y in zip(q1,p1)]
    assert min(w)>0
    first=lfrac(sum(Fraction(x,3*P)*u**3 for x,u in zip(p1,w)))
    sec_lo=sec_hi=Fraction(0)
    for x,rr,(l,h) in zip(O,r,powers):
        fac=Fraction(rr,R)/prod(w[i] for i in x)
        sec_lo+=fac*l
        sec_hi+=fac*h
    dual=add(first,(lfrac(sec_lo)[0],lfrac(sec_hi)[1]))
    reward=averaged(list(zip(q,B)),Q)
    ma=averaged([(x,log2(x*P,y*Q)) for x,y in zip(q1,p1)],3*Q)
    co=averaged([(x,log2(x*R,y*Q)) for x,y in zip(q,r)],Q)
    primal=sub(sub(reward,ma),co)
    assert dual[1]>=primal[0]
    assert (dual[1]-primal[0])*10**11<SCALE
    print('fixed-reference feasible score (bits per block)',fmt(primal))
    print('fixed-reference dual upper enclosure (bits per block)',fmt(dual))
    print('proved primal to optimum gap < 1e-11 bits per block')
    check_nonadditivity()

if __name__=='__main__':cert()
