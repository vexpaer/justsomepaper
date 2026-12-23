"""Exact arithmetic replay of the rank-five four-base threshold supplement.
Finite tests check proof inequalities; they do not replace the general proof.
"""
from fractions import Fraction as Q
from itertools import product

struct=0
tri=[]
for tau in range(4,101):
    for rho in range(5,101):
        n=tau*rho;a=(tau-1)*(rho-2)+1;b=(tau-1)*(rho-1)+1;B=(tau-2)*(rho-2)
        assert 3*a-3*(rho-3)>n
        assert a+b-(rho-3)>n
        assert 2*a-(rho-3)>tau*(rho-1)
        assert 4*b-2*n>4*(rho-3)
        assert Q(3*b-n,2)+3*B-3*(rho-3)>n
        assert Q(3*b-n,2)+3*B-3*(rho-3)-n==Q((6*tau-21)*rho-15*tau+48,2)
        S=n-(3*B-2*(rho-3))
        if S>=0:tri.append((tau,rho,S))
        struct+=1
assert all(tau==4 or (tau==5 and rho in (5,6)) for tau,rho,S in tri)
# For each feasible abstract region tuple, enumerate independently the needed complementary counts.
# Cases are determined by the normalized S, ell offset, not by ground-set size.
checks=0;worst={}
for tau,rho in [(4,5),(4,17),(5,5),(5,6)]:
    S=(8-2*tau)*rho+6*tau-18
    for v in product(range(S+1),repeat=8):
        s12,s13,s23,t,r1,r2,r3,u=v;rs=(r1,r2,r3);R=sum(rs)+u
        if s12+s13+s23+2*t+R!=S:continue
        if t>rho-3:continue
        off=(tau-4)*rho-3*tau+10
        ell=(off+s12+s13+t+r1,off+s12+s23+t+r2,off+s13+s23+t+r3)
        if min(ell)<1 or max(ell)>rho-1:continue
        possible=[i for i in range(3) if R-rs[i]>=3-ell[i]]
        # Combine union bound from actual single-hyperplane slack with common exceptional count.
        cost=sum(Q(rho-1-ell[i],tau*(rho-ell[i])) for i in possible)
        if possible and min(3-ell[i] for i in possible)>0:
            cost=min(cost,Q(R,tau*min(3-ell[i] for i in possible)))
        assert cost<Q(2,tau),(tau,rho,v,ell,possible,cost)
        if tau==5:assert not possible
        worst[(tau,rho)]=max(cost,worst.get((tau,rho),Q(0)))
        checks+=1
# Direct boundary equality contradiction for both k=1 and k=2.
boundary=0
for tau,x in product(range(4,101),range(1,101)):
    assert Q(tau+x,tau)>1-Q(2,tau)
    assert Q(2*tau+2*x,tau)>2*(1-Q(2,tau))+Q(2*(x+1),tau)
    boundary+=1
print(struct,'exact structural parameter pairs; non-pencil candidates',len(tri))
print(checks,'triangle tuples; exact bounds',worst)
print(boundary,'strict boundary parameter pairs; PASS')
