from fractions import Fraction as F
from itertools import combinations,product
def qchoices(e):
    return ([e,2*e] if e%2 and e>=3 else [2*e])
def exact_egyptian(n, residual=F(1), prefix=()):
    if n==0:
        if residual==0: yield prefix
        return
    if residual<=0:return
    lo=max(2,prefix[-1] if prefix else 2)
    hi=int(n/residual)
    for e in range(lo,hi+1):
        if prefix.count(e)>=len(qchoices(e)):continue
        yield from exact_egyptian(n-1,residual-F(1,e),prefix+(e,))
def qtup(es):
    distinct=sorted(set(es))
    for groups in product(*(combinations(qchoices(e),es.count(e)) for e in distinct)):
        yield tuple(sorted(q for row in groups for q in row))
critical3=sorted(set(q for es in exact_egyptian(3) for q in qtup(es)))
critical4=sorted(set(q for es in exact_egyptian(4) for q in qtup(es)))
assert critical3==[(3,4,12),(4,6,12)]
assert len(critical4)==19
qpool=(3,4,5,6,8,10,12)
e=lambda q:q if q%2 else q//2
super3=[Q for Q in combinations(qpool,3) if sum(F(1,e(q)) for q in Q)>1]
assert len(super3)==7
print('critical N3',critical3,'supercritical N3',super3,'critical N4',critical4)
# Rational strip bound for all kappa<=1/100:
# lambda<=3(1+k)/4, 0<=v<=25/8<4.
k0=F(1,100)
assert F(3,4)*(1+k0)/(1-k0*k0-F(3,4)*(1+k0))==F(25,8)
# each binomial error <= r/(1-r); product error/k <= (a+b)/(1-(a+b)k+abk^2)
a,b=F(5,4),F(5)
assert (a+b)/(1-(a+b)*k0)<7
assert F(14)/(1-7*k0)<16
for Q in super3:
    d=sum(F(1,e(q)) for q in Q)-1
    k=min(k0,d/32)
    assert 16*k<=d/2
    print(Q,'delta=',d,'threshold=',k)
print('PASS exact classification, v bound and uniform fixed-strip constants')
