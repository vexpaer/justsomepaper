#!/usr/bin/env python3
"""Independent direct Boolean-incidence, cut, and arithmetic audit of R353."""
from itertools import combinations
from math import comb

# Actual sets, not the binomial-count recurrence from the manuscript.
count=0
for n in range(6,13):
    V=frozenset(range(n)); pairs=list(map(frozenset,combinations(V,2)))
    for mask in range(1<<n):
        c=frozenset(i for i in V if mask>>i&1)
        kval=len(c)
        val=(2*(n-1)*(n-2)*sum(v in c for v in V)
             -4*sum(bool(c-p) for p in pairs)
             -2*(n-2)*sum(p<=c for p in pairs)
             -(n-4)*sum(len(c-{v})>=2 for v in V)
             -sum(2*(n-2)*(n-k) for k in range(4,n+1) if kval>=k))
        assert val==(n-2)*(n-4)*(1 if kval==2 else 3 if kval>=3 else 0)
        count+=1
print('direct set incidences',count)
# Independent bound via the lower incoming capacity needed for each of the cases.
count=0
for tau in range(3,101):
    for x in range(-100,101):
        for s in (0,1):
            lower=max(0,tau*x-s,int(s==1 and x==0))
            assert 3*lower>=tau*x+3*s
            count+=1
print('cell-flow checks',count)
count=0
for n in range(6,501):
    for tau in range(3,n//2+1):
        m=tau*(n-1)
        UQ=comb(n,2)*(n-1)-2*m
        UI=-m
        UY=n*(n-2)-2*m
        g=3*(n-2)*(n-4)*(n-1)-(4*UQ+2*(n-2)*UI+(n-4)*UY)
        assert g==n*n+8*n-12+4*(tau-3)*(n-1)**2>0
        count+=1
print('gap checks',count)

# Independent brute force over all 2^16 vertex subsets; cut weight from arcs,
# never from discrepancy. Parallel edges counted by their dedicated identities.
N=[[0,1,6],[0,0,1],[2,3,6],[2,2,3],[4,5,6],[4,4,5],[0,1,5],[1,2,3],[3,4,5]]
arcs=[(p,7+j) for j,ns in enumerate(N) for p in ns]
assert [sum(p==i for p,q in arcs) for i in range(7)]==[4]*6+[3]
assert [sum(q==i for p,q in arcs) for i in range(7,16)]==[3]*9
cuts=[]
for mask in range(1,(1<<16)-1):
    inward=sum(bool(mask>>q&1) and not(mask>>p&1) for p,q in arcs)
    if inward: continue
    outward=sum(bool(mask>>p&1) and not(mask>>q&1) for p,q in arcs)
    f=(mask>>7).bit_count()-(mask&127).bit_count()
    assert outward==(mask&63).bit_count()-3*f
    cuts.append((mask,outward,1+f))
assert min(w for _,w,_ in cuts)==3
P=[(0,1),(2,3),(4,5)]
bases=[pair for pair in combinations(range(6),2) if all(sum(mask>>i&1 for i in pair)>=rhs for mask,_,rhs in cuts)]
assert set(bases)==set(combinations(range(6),2))-set(P)
print('all 65534 proper vertex masks; valid shores',len(cuts),'bases',len(bases))
print('PASS; these finite audits supplement the symbolic proof, not a classification of ACZ Question 8.1.')
