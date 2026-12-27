"""Independent count-region replay, exact fractions and integer constraints."""
from fractions import Fraction as F
from itertools import product
def comps(n,k,caps):
    if k==1:
        if 0<=n<=caps[0]:yield (n,)
        return
    for i in range(min(n,caps[0])+1):
        for t in comps(n-i,k-1,caps[1:]):yield (i,)+t
def idxsize(v,m):return sum(v[j] for j in range(8) if j&m==m)
tested=0
for tau in (4,5,6,7):
    E=4*tau
    # Triple intersection has rank <=1 (simple); pair intersections size
    # >= 2*tau-4 and <=2*tau. Enumerate their actual sizes first.
    best=F(0);count=0
    for t,P12,P13,P23 in product(range(2),*[range(2*tau-4,2*tau+1)]*3):
        off=E-P12-P13-P23+2*t
        if off<0:continue
        for only in comps(off,4,[off]*4):
            u,r1,r2,r3=only;v=[u,r1,r2,P12-t,r3,P13-t,P23-t,t]
            if min(v)<0:continue
            planes=[idxsize(v,m) for m in (1,2,4)]
            if not all(3*tau-2<=x<=3*tau for x in planes):continue
            count+=1
            # Exact available region capacities + rank limits for pair lines,
            # triple point and three planes. Enumerate actual legal types.
            masks=[1,2,4,3,5,6]
            sizes=[idxsize(v,m) for m in masks]
            ranks=[3]*3+[2]*3
            bad=[i for i in range(6) if sizes[i]>(tau-1)*ranks[i]]
            failures=set()
            for b in comps(4,8,v):
                if b[7]>1 or any(idxsize(b,m)>r for m,r in zip(masks,ranks)):continue
                for i in bad:
                    if sizes[i]-idxsize(b,masks[i])>(tau-1)*ranks[i]:failures.add(i)
            # Reverse Markov per active flat; also Markov on exceptional
            # singleton regions when all active planes have low excess.
            ls=[sizes[i]-(tau-1)*ranks[i] for i in range(6)]
            bound=sum((F(ranks[i]-ls[i],tau*(ranks[i]-ls[i]+1)) for i in failures),F(0))
            if tau==4 and all(i<3 for i in failures) and failures:
                req=min(3-ls[i] for i in failures)
                if req>0:bound=min(bound,F(u+r1+r2+r3,tau*req))
            assert bound<F(2,tau),(tau,v,failures,bound)
            best=max(best,bound)
    tested+=count
    print(tau,count,best)
assert tested>0
# Symbolic sharpness construction: independent check of marginals and failure.
for tau in range(3,24):
    for r in range(4,81):
        sizes=((tau-2)*(r-2)+2,tau+r-3,tau+r-4,1)
        types=[(0,1,r-1,0),(0,r-1,0,1),(1,0,r-2,1),(r-2,1,1,0)]
        p=[F(r*r-5*r+5,tau*(r-1)*(r-2)),F(r-2,tau*(r-1)),F(1,tau*(r-1))]
        p.append(1-sum(p));assert all(x>0 for x in p)
        assert [sum(x*b[j] for x,b in zip(p,types)) for j in range(4)]==[F(x,tau) for x in sizes]
        badprob=0
        for x,(a,b,c,d) in zip(p,types):
            assert a<=r-2 and a+b<=r-1 and a+c<=r-1
            if sizes[0]+sizes[1]-a-b>(tau-1)*(r-1) or sizes[0]+sizes[2]-a-c>(tau-1)*(r-1):badprob+=x
        assert badprob==(2-F(1,r-1)-F(1,r-2))/tau
print('PASS independent triangle region checks and 1617 sharpness cases')
