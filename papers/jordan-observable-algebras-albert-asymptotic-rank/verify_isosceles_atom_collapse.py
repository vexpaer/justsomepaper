"""Audit the exact median-atom collapse interval for weights (m,1,1)."""
from fractions import Fraction as F
from math import sqrt
from random import Random

def gpasses(m,q):
    return 1-q*q >= (2-m*q)**2

def poly(m,B,t):
    return (1-m*m)*t**3+2*(m*m-1)*t*t+(2*B-m*m-2*B*B)*t+B*B

count=proof_cases=reject=0
for n in range(174,200):
    m=F(n,100)
    for j in range(101):
        c=(2-m)*F(j,100)
        q1,q2=(m-c)/2,(m+c)/2
        B=(m*m-c*c)/4
        accepted=gpasses(m,q2)
        if accepted: assert gpasses(m,q1) and q1*q1>F(2,3)
        else:
            assert poly(m,B,q2*q2)<0
            reject+=1
        proof_cases+=1
        for k in range(31):
            q=q1+(q2-q1)*F(k,30)
            t=q*q
            lhs=t*t*(1-t)-(1-t)**2*(m*m*t-(t+B)**2)-t*t*(2-B-t)**2
            assert lhs==poly(m,B,t)
            if accepted: assert lhs>=0
            count+=1

def tested_derivative(m,c,q,z):
    h=sqrt(max(0,1-q*q))
    co=(m*m+4*q*q-c*c)/(4*m*q)
    return sqrt(h*h+q*q*z*z)-2+m*(q*co-h*z*sqrt(max(0,1-co*co)))

rng=Random(1618)
numerics=0
for _ in range(120):
    m=sqrt(3)+(2-sqrt(3))*rng.random()
    c=(2-m)*rng.random()
    q1,q2=(m-c)/2,(m+c)/2
    cutoff=2*(2*m+sqrt(m*m-3))/(m*m+1)-m
    vals=[tested_derivative(m,c,q1+(q2-q1)*i/40,j/80)
          for i in range(41) for j in range(81)]
    if c<=cutoff: assert min(vals)>-1e-12
    else: assert vals[-81]<0
    numerics+=len(vals)
print(f"PASS: {proof_cases} rational parameter pairs, {count} exact polynomial checks, "
      f"{reject} rejected endpoints; {numerics} direct angle/radius evaluations")
