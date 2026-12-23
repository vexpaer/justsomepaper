"""Exact arithmetic replay for the pencil-collapse scope, not enumeration of all matroids."""
from fractions import Fraction as Q

cases=0
for tau in range(5,13):
    for rho in range(7,24):
        assert (2*tau-8)*rho>6*tau-18
        assert (tau-4)*rho>3*tau-10
        assert (tau-3)*rho>3*tau-8
        assert (tau-3)*rho>4*tau-9
        assert 2*((tau-1)*(rho-1)+1)-tau*rho==(tau-2)*(rho-2)
        assert Q(4,tau)<1
        # common axis size >= (tau-2)(rho-2) gives slack <= 2(rho-2).
        for s in range(1,2*(rho-2)+1):
            for x in range(1,rho-1):
                for y in range(x,rho-1):
                    if x+y<s:continue
                    if 2*x>=s:
                        assert Q(s,tau*min(x,s+1))<=Q(2,tau)
                    else:
                        c2=Q(1,s-x)
                        c1=Q(s-2*x,(s-x)*(x+1))
                        assert c1>0 and c2>0
                        assert c1*(x+1)+c2*x==1
                        assert c2*min(s+1,y)>=1
                        v=(c1*x+c2*s)/tau
                        assert v==Q(2,tau)-Q(s-2*x,tau*(s-x)*(x+1))
                        assert v<Q(2,tau)
                    cases+=1
print(f"{cases} exact parameter instances; rank/packing thresholds and coupled failure arithmetic PASS")
