"""Exact full-turn subset minimax, independent of the strategy proof."""
from functools import lru_cache
from itertools import product

@lru_cache(None)
def V(S,d):
    if not S:return -d
    if sum(S)<=d:return sum(S)-d
    vals=[]
    for mask in range(1,1<<len(S)):
        T=tuple(x for j,x in enumerate(S) if mask>>j&1)
        # A crossing turn is possible iff some last counter is sufficient.
        # Equality stops the turn; deficit zero admits only a singleton.
        if (len(T)==1 or sum(T)-max(T)<d) and sum(T)>=d:
            R=tuple(x for j,x in enumerate(S) if not(mask>>j&1))
            vals.append(-V(R,sum(T)-d))
    return max(vals)

n1=n2=n3=0
for x in range(1,41):
    for a in [x+2,x+3,2*x+3,10*x+2]:
        for b in set([max(a+2,2*x-1),max(a+2,2*x-1)+1,a+x,a+x+1,max(a+2,2*x-1)+100,1000*a+1]):
            if b<max(a+2,2*x-1):continue
            assert V((x,a,a+1,b,b+1),x)==0
            n1+=1
        if a+x>=a+2:
            assert V((x,a,a+1,a+x,a+x+1),x)==0
            n3+=1
        V.cache_clear()
for u1,g2,g3,g4 in product(range(1,15),(0,1,5,51),(0,1,3,299),(0,1,11,999)):
    u2=u1+2+g2
    u3=max(u2+2,2*u1-1)+g3
    u4=max(u3+2,2*u2-1)+g4
    B=(u1,u1+1,u2,u2+1,u3,u3+1,u4,u4+1)
    assert V(B,0)<=0
    n2+=1
    V.cache_clear()
print(f"ALL_PASS: unified ST={n1}, equality boundary={n3}, B4 expanded defense={n2}")
