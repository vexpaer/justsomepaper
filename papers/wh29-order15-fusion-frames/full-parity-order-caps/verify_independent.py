from math import gcd
checks=0
for m in range(4,2001,2):
    a,b=m-1,m+1
    assert gcd(a*a-1,b*b-1)==m*gcd(m-2,4); checks+=1
    for k in range(1,13):
        g=2**k
        if (a*a-1)%g or (b*b-1)%g: continue
        for eps in (1,-1):
            for q in range(-m+1,m+1):
                if q==m and (eps==1 or m%4==0): continue
                if (a*q-(3*m-m*m))%(2*g) or (eps*b*q+m+m*m)%(2*g): continue
                assert (q+eps*m)%(2*g)==0
                assert (m if eps==1 else m*(m-2))%g==0
                if q!=m: assert g<m
                if m%4==2: assert g<=8
                if m in (4,8,16): assert g<=m//2
                checks+=1
assert gcd(9**2-1,11**2-1)==40 # no 16 divides 40
assert gcd(7**2-1,9**2-1)==16
print("PASS",checks,"exact congruence and orbit-divisibility checks")
