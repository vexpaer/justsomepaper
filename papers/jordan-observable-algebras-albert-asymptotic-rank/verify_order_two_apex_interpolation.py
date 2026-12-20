"""Numerical diagnostics for the order-two interpolation, not a proof."""
from math import sqrt
def g(x): return min(1-x*x, .75)
def value(k,x,y): return x*y+sqrt(max(0,(g(x)/2 if k==2 else (1-x*x)/3)*g(y)))
def maxim(k,A,B,c):
    lo=max(0,(c-B)/A); hi=min(1,c/A)
    def score(x): return value(k,x,min(1,max(0,(c-A*x)/B)))
    for _ in range(70):
        x=(2*lo+hi)/3; y=(lo+2*hi)/3
        if score(x)<score(y): lo=x
        else: hi=y
    return score((lo+hi)/2)
def root(u):
    lo=0; hi=.5
    for _ in range(70):
        x=(lo+hi)/2
        if 2*x+x/(2*sqrt(1-x*x))<u: lo=x
        else: hi=x
    return (lo+hi)/2
lo=0; hi=.5
for _ in range(70):
    x=(lo+hi)/2
    if x+x/(2*sqrt(1-x*x))<.5: lo=x
    else: hi=x
xi=(lo+hi)/2
N=0
for i in range(1,4000):
    u=i/2000
    assert abs(maxim(2,1,1,u)-value(2,u/2,u/2))<1e-12
    x=root(u) if u<=xi+.5 else u-.5 if u<=1 else u/2
    assert abs(maxim(3,1,1,u)-value(3,x,u-x))<1e-12
    N+=2
for A in (.1,.25,.5,1,2,4,10):
 for B in (.1,.25,.5,1,2,4,10):
  for k in (2,3):
   prev=value(k,0,0)
   for i in range(1,161):
    c=(A+B)*i/161
    ans=maxim(k,A,B,c)
    assert ans>prev
    for j in range(21):
     cap=j*c/20
     lo=max(0,(cap-B)/A); hi=min(1,cap/A)
     for v in (0,.1,.3,.5,.7,.9,1):
      x=lo+v*(hi-lo); y=max(0,min(1,(cap-A*x)/B))
      assert ans+1e-12>=value(k,x,y)
    prev=ans; N+=1
print(f"PASS: {N} tested budgets, including both equal-mass branches")
