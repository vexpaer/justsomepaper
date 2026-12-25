from fractions import Fraction as F
from itertools import product
from math import prod
from verify import cases,P,evaluate

def direct(primes, heights,caps):
    sig=[F(1,p-1) if h is None else (1-F(1,p**h))/(p-1) for p,h in zip(primes,heights)]
    count=0
    def correction(i, u=1, j=0):
        nonlocal count
        if caps[i]-1 <= caps[i]*sig[i]*u:
            return F(0)
        if j==i:
            count+=1
            return caps[i]-1-caps[i]*sig[i]*u
        p,h,c=primes[j],heights[j],caps[j]
        def w(e):
            if e==0:return 1-c/p
            if h is not None and e==h:return c/p**e
            return c*(p-1)/p**(e+1)
        out=F(0)
        e=0
        while (h is None or e<=h) and caps[i]-1>caps[i]*sig[i]*u*(e+1):
            out+=w(e)*correction(i,u*(e+1),j+1)
            e+=1
        return out
    vals=[]
    for i in range(len(primes)):
        c=caps[i]
        mean=prod(1+y*s for y,s in zip(caps[:i],sig[:i]))
        vals.append(c*sig[i]*mean-c+1+correction(i))
    return sum(vals),count

for name,n,j,h,cs,bound in cases:
    a=[None]*n;a[j]=h;c=list(map(F,cs.split()))
    L,k=direct(P[:n],a,c)
    assert L == evaluate(P[:n],a,c)[0] and L<bound
    print(name,"exact independent recursive correction states",k,"PASS")
print("ALL INDEPENDENT CHECKS PASSED")
