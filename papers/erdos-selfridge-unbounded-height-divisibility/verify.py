from fractions import Fraction as F
from collections import defaultdict
from math import ceil
P=[3,5,7,11,13,17,19,23,29,31,37,41]
cases=[
 ("rank10_v3_le2",10,0,2,"9/5 4/3 3/2 5/3 3/2 8/5 9/5 11/5 7/3 15/7",F(924,1000)),
 ("rank10_v5_le1",10,1,1,"2 5/3 3/2 5/3 3/2 8/5 9/5 11/5 7/3 15/7",F(939,1000)),
 ("rank11_v3_le2",11,0,2,"9/5 4/3 3/2 5/3 3/2 8/5 9/5 11/5 7/4 15/7 3",F(963,1000)),
 ("rank11_v5_le1",11,1,1,"2 5/3 3/2 5/3 3/2 8/5 9/5 22/13 7/3 15/7 9/4",F(988,1000)),
 ("rank12_v3_le2",12,0,2,"9/5 4/3 3/2 5/3 3/2 8/5 9/5 22/13 7/4 15/7 2 5/2",F(997,1000))]
def evaluate(p,a,c):
    sig=[F(1,x-1) if h is None else sum((F(1,x**k) for k in range(1,h+1)),F(0)) for x,h in zip(p,a)]
    B=max(ceil(1/s) for s in sig)
    mu=F(1); v={1:F(1)}; L=F(0); cnt=0
    for i,(x,h,y,s) in enumerate(zip(p,a,c,sig)):
        assert 1<=y<=x
        ell = y*s*mu-(y-1)+sum((z*max(F(0),y-1-y*s*u) for u,z in v.items()),F(0))
        assert ell>=0
        L+=ell
        if i==len(p)-1:break
        w=defaultdict(F)
        def tail(k):
            if k==0:return F(1)
            if h is not None and k>h:return F(0)
            return y/x**k
        for u,z in v.items():
            for e in range((B-1)//u):
                t=tail(e)-tail(e+1)
                assert 0<=t<=1
                if t:w[u*(e+1)]+=z*t
                cnt+=1
        mu*=1+y*s
        v=w
        assert sum(v.values())<=1
    return L,B,cnt
if __name__=="__main__":
    for name,n,j,h,cs,bound in cases:
        a=[None]*n;a[j]=h
        c=list(map(F,cs.split()))
        assert len(c)==n
        L,B,cnt=evaluate(P[:n],a,c)
        assert L<bound<1
        print(name, "exact=",L, "bound=",bound, "decimal=",float(L),"B=",B,"transitions=",cnt)
    print("ALL EXACT CHECKS PASSED")
