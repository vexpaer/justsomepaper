"""Numerical replay of unequal-mass interpolation; not a proof."""
from math import sqrt
def solve(A,B,c,d):
    lo=max(0,(c-B)/A); hi=min(1,c/A)
    def f(x):
        y=min(1,max(0,(c-A*x)/B))
        return x*y+d*sqrt(max(0,(1-x*x)*(1-y*y)))
    bounds=(lo,hi)
    for _ in range(90):
        m=(2*lo+hi)/3; n=(lo+2*hi)/3
        if f(m)<f(n): lo=m
        else: hi=n
    return f((lo+hi)/2), f, bounds
N=0
for A in (.15,.3,.7,1,2,5,11):
 for B in (.15,.35,.7,1,2,4,10):
  for d in (0.11,0.25,0.433,0.5,0.577,0.8,0.94):
   prev=d
   for j in range(1,80):
    c=(A+B)*j/80
    H,f,(l,h)=solve(A,B,c,d)
    assert prev<H<1
    assert H>=max(f(l+(h-l)*k/100) for k in range(101))-1e-12
    assert abs(solve(B,A,c,d)[0]-H)<1e-11
    if A==B: assert abs(H-(d+(1-d)*(c/(2*A))**2))<1e-12
    prev=H; N+=1
   c=min(A,B)*1e-3
   expected=(1-d*d)/(2*(d*(A*A+B*B)+2*A*B))
   assert abs((solve(A,B,c,d)[0]-d)/c**2-expected)<1e-4
   s=min(A,B)*1e-5
   expected=2*(1-d*d)/(A+B+sqrt((A-B)**2+4*d*d*A*B))
   assert abs((1-solve(A,B,A+B-s,d)[0])/s-expected)<1e-4
print(f"PASS: {N} interpolation parameter groups and 686 endpoint checks")
