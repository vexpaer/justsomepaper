#!/usr/bin/env python3
"""Independent integer cross-multiplication checks of the finite gaps."""
from math import prod,comb
n=0
def yes(x):
 global n
 assert x;n+=1
D=10**10; fl=7476743906; fh=7476743907
yes(16*fl**4<5*D**4<16*fh**4)
cases=[
 (80000,[79989,81349,79109,76869,56709],7,250,[(0,2342,100000),(500000,1658,100000),(1000000,973,100000),(1500000,289,100000),(1700000,154,1000000)]),
 (4880000000,[4879994409,4881263209,4878676809,4875831769,4868331209],53,100000,[(0,194,1000000),(100,938,10000000),(150,435,10000000),(190,323,100000000)])
]
for wden,w,ln,ld,rows in cases:
 yes(min(w)>0)
 yes(16*w[0]*w[1]-5*wden*w[1]+5*wden*w[0]>0)
 for i in range(1,4):yes(w[i]>w[i+1])
 Q=prod(w)
 for off,a,b in rows:
  x=fl-off
  numerator=16*x**4*Q-5*wden*sum(comb(4,k)*x**(4-k)*(D-x)**k*(Q//w[k]) for k in range(5))
  denominator=5*D**4*Q
  yes(numerator>0)
  yes(min(w)*numerator*ld*b > a*wden*denominator*ln)
print('PASS:',n,'independent integer comparisons.')
