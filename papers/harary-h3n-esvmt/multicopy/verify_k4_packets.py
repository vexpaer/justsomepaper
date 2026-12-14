from collections import Counter
from itertools import permutations

ROWS = ((1,6,9,10,8,5),(2,3,12,11,7,4),
        (1,8,14,12,11,7),(2,9,18,16,10,5),(3,6,17,15,13,4))
INC = ((0,1,2),(0,3,4),(1,3,5),(2,4,5))
REVERSE = {2,3}

def packets(pattern, repetitions):
    indices=[0,0]
    out={}
    for c in pattern*repetitions:
        out[c,indices[c]]=tuple(indices)
        indices[c]+=1
    return out

E=packets([1,0,0,1,1],6)
V=packets([0,0,1,1,1],4)
for c,rs in enumerate((ROWS[:2],ROWS[2:])):
    assert sorted(i for r in rs for i in r)==list(range(1,(12,18)[c]+1))
    ordinals=[]
    for r in rs:
        for inc in INC:
            k=sum(r[e] for e in inc)-(16,23)[c]
            ordinals.append(k)
            # Symbolic coefficients of p and q including copy-offset term.
            coeff=[sum(E[c,r[e]-1][d] for e in inc)+int(c==d) for d in (0,1)]
            assert coeff==[14+V[c,k][0],21+V[c,k][1]]
    assert sorted(ordinals)==list(range((8,12)[c]))

def construct(p,q):
    t=2*p+3*q
    sizes=(p,q)
    el=set();vl=set();si=set()
    for c,rs in enumerate((ROWS[:2],ROWS[2:])):
        w=sizes[c]
        for r in rs:
            for k in range(1,w+1):
                e=[E[c,rank-1][0]*p+E[c,rank-1][1]*q+
                   (w+1-k if j in REVERSE else k)
                   for j,rank in enumerate(r)]
                el.update(e)
                for inc in INC:
                    s=sum(e[j] for j in inc)
                    si.add(s);vl.add(17*t+2-s)
    assert el==set(range(1,6*t+1))
    assert si==set(range(7*t+2,11*t+2))
    assert vl==set(range(6*t+1,10*t+1))

for p in range(41):
    for q in range(41):
        if p or q: construct(p,q)
for r in permutations(range(1,7)):
    assert sorted(sum(r[e] for e in inc) for inc in INC)!=list(range(9,13))
print('20 exact affine coefficients and three interval bijections checked; 1680 (p,q) replays; 720 single-K4 obstructions.')

