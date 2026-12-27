"""Independent whole-turn enumeration with exact integer values."""
from functools import lru_cache
from itertools import combinations
@lru_cache(None)
def whole(S,d):
    if not S or sum(S)<=d:return sum(S)-d
    best=None
    for k in range(1,len(S)+1):
        for T in combinations(S,k):
            t=sum(T)
            if t<d or (k>1 and t-max(T)>=d):continue
            val=-whole(tuple(a for a in S if a not in T),t-d)
            best=val if best is None else max(best,val)
    assert best is not None
    return best
@lru_cache(None)
def single(S,d):
    if not S:return -d
    return max(single(S[:i]+S[i+1:],d-a) if a<d else -single(S[:i]+S[i+1:],a-d) for i,a in enumerate(S))
def check(S,d,predicate):
    v=whole(S,d);assert v==single(S,d),(S,d,v,single(S,d))
    assert predicate(v),(S,d,v)
    whole.cache_clear();single.cache_clear()
def pair(x):return (x,x+1)
count=[0]*5
for x in range(1,17):
    for t in range(x+3,4*x+10):
        check((x,t,t+1),x+3,lambda v:v<=0);count[0]+=1
    for a in range(x+2,x+8):
        for b in range(a+2,3*x+12):
            if a>=x+3 or (2*b>3*x+3 and b!=2*x+4):
                check((x,*pair(a),*pair(b)),x+2,lambda v:v<=0);count[1 if a>=x+3 else 2]+=1
for x in range(1,12):
    for a in range(x+2,x+6):
        for b in range(max(a+2,2*x-1),max(a+2,2*x-1)+6):
            for c in range(max(b+2,2*a-1),max(b+2,2*a-1)+6):
                if a>=x+3 or (2*b>3*x+3 and 2*x+4 not in (b,c)):
                    check((*pair(x),*pair(a),*pair(b),*pair(c)),0,lambda v:v==0);count[3 if a>=x+3 else 4]+=1
check((1,3,4,6,7),3,lambda v:v==2)
print("PASS: triple, R interior, R boundary, four-pair interior, four-pair boundary =",count)
print("PASS: sharp boundary witness (1,3,4,6,7), deficit 3, value 2")
