"""Independent height-table enumeration, plus abstract types and join verification."""
import itertools,collections,re
from math import prod
for dims,cap in [((2,2,2,3),24),((2,2,2,4),29),((3,3,3),27),((3,3,4),27),((3,4,4),27),((4,4,4),27)]:
    shape=dims[:-1];height=dims[-1]
    coords=list(itertools.product(*(range(q) for q in shape)))
    heights={}
    counts=collections.Counter()
    def go(i,s):
        if s>cap:return
        if i==len(coords):
            counts[s]+=1
            return
        a=coords[i]
        parents=[a[:j]+(a[j]-1,)+a[j+1:] for j in range(len(a)) if a[j]]
        upper=min([height]+[heights[x] for x in parents])
        for h in range(upper+1):
            heights[a]=h
            go(i+1,s+h)
        del heights[a]
    go(0,0)
    line=next(l for l in open('boxes.log') if l.startswith('D '+' '.join(map(str,dims))+' min'))
    original={int(r):int(c) for r,c,d in re.findall(r'(\d+):(\d+):(\d+)',line)}
    assert counts==original,(dims,counts,original)
    print(dims, 'independent counts',sum(counts.values()),'PASS')
types={}
for l in open('def.txt'):
    s=l.split();n=int(s[1][2:]);fs=list(map(int,s[5:]))
    assert len(fs)==25 and s[3]=='rank=24'
    canon=min(tuple(sorted(sum(1<<p[i] for i in range(n) if m>>i&1) for m in fs)) for p in itertools.permutations(range(n)))
    types[canon]=n
assert len(types)==7
print('98 deficient presentations yield 7 isomorphism types.')
for fs,n in types.items():
    facets=[m for m in fs if not any(m!=h and m&h==m for h in fs)]
    if n==5:assert sum(m.bit_count()==2 for m in fs)==10
    else:
        found=False
        for A in range(1,1<<(n-1)):
            B=((1<<n)-1)^A
            L={m&A for m in fs};R={m&B for m in fs}
            if len(L)==len(R)==5 and {x|y for x in L for y in R}==set(fs):found=True
        assert found
    print(n,facets)
