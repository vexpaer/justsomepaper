from functools import lru_cache
from itertools import product
def exact(S,d):
    @lru_cache(None)
    def M(S,d):
        if not S:return -d
        if sum(S)<=d:return sum(S)-d
        n=len(S); best=-10**20
        for mask in range(1,1<<n):
            A=[S[i] for i in range(n) if mask>>i&1]
            s=sum(A)
            if (s>=d and s-max(A)<d) or (d==0 and len(A)==1):
                T=tuple(S[i] for i in range(n) if not mask>>i&1)
                best=max(best,-M(T,s-d))
        return best
    return M(tuple(sorted(S)),d)
n=0
for a in [3,4,5,6,10,23,100]:
    for b in [a+2,a+3,2*a+1,3*a+5]:
        for c in [2*b+1,2*b+2,3*b,7*b+3]:
            for e in [c+2,c+3,c+10,2*c,1000*c+1]:
                B=[a,a+1,b,b+1,c,c+1,e,e+1]
                assert exact(B,0)==0,(B,exact(B,0))
                assert exact([a,b,b+1,c,c+1,e,e+1],a+1)==0
                n+=1
print(n, 'exact independent full turns, all tie and explicit opening')

