from math import isqrt
count = 0
def f(m,d): return 4*m*m-(12*d+2)*m-3*d*d+d
for d in range(1,501):
    p=10*d//3+1
    root_floor=(6*d+1+isqrt(48*d*d+8*d+1))//4
    assert f(root_floor,d)<=0<f(root_floor+1,d)
    assert f(p,d)>0
    for P in range(d+1,p+1):
        x=P-d
        # exact closed-form sum, checked by direct summation for d<=60
        val=x*x+x+4*p*p-(8*d+2)*p
        if d<=60:
            assert val==2*sum(2*p+P-3*d-1-min(j+2*d,P+d) for j in range(p))
        assert val-2*d*(2*p+P)>=f(p,d)>0
        count+=1
    for k in (2,3,4,5,10,25,50,100,1000):
        assert 2*(k-1)**2*d+2-k>0
        count+=1
for d in range(1,36):
    for p in (3*d+1,10*d//3+1):
        for P in range(p+1):
            for Q in range(p+1):
                s=min(d,P)+min(d,Q)
                if p<10*d//3+1 and s>(3*d+2)//2: continue
                T=max(1+2*s,3+min(P+min(d,Q),Q+min(d,P)))
                for B in (P,Q):
                    assert 3*(p-2*d)>T-1 or p*(3*p+B-3*d-min(d,B)-(T-1))>d*(3*p+B)
                count+=1
print(f'{count} exact arithmetic checks passed. Not a Lean or end-to-end circulation verification.')
