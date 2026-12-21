from fractions import Fraction as F
import random
R=random.Random(3775)
k=0
for a in [F(10+i,10) for i in range(1,5)]+[F(101+i,100) for i in range(39)]:
    b=F(1); c=a*a-1
    la=1/(a*(1-c)); t=la*c
    g=[t,F(1),F(0)]
    for j in range(3,26):
        g.append(-a*g[-1]-c*g[-2])
    assert g[3:5]==[-c,a*c]
    for n in range(3,24):
        H=[F(R.randrange(-10,11)) for _ in range(n-2)]
        def mul(h,f,i):
            return sum((f[j]*h[i-j] for j in range(len(f)) if 0<=i-j<len(h)),F(0))
        X=[mul(H,[c,a,b],i) for i in range(n)]
        Y=[mul(H,[b,a,c],i) for i in range(n)]
        assert all(mul(Y,g,i)==la*X[i] for i in range(n))
        assert all(mul(Y,g,i)==0 for i in range(n,n+3))
        assert all(sum((g[j-i]*X[j] for j in range(i,n)),F(0))==la*Y[i] for i in range(n))
        assert sum(x*x for x in X)==sum(y*y for y in Y)
        assert [[g[2],g[1]],[g[3],g[2]]]==[[F(0),F(1)],[-c,F(0)]]
        k+=1
print(k,'exact rational finite-section equality, norm and tail-block checks')
