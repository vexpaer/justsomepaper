#!/usr/bin/env python3
"""Exact finite checks for the character calculation and sample reductions."""
from math import isqrt

radicands = (-1, -2, -3, -5, -6, -7, -10, -15, -30, -42)
gens = (-1, 2, 3, 5, 7)
def mask(d):
    return sum(1 << i for i,g in enumerate(gens) if (d < 0 if g < 0 else d % g == 0))
masks = [0] + [mask(d) for d in radicands]
G = len(gens)
def sign(x,y):
    return (-1)**((x&y).bit_count())
checks=0
for a in masks:
    for b in masks:
        assert sum(sign(a,y)*sign(b,y) for y in range(1<<G)) == ((1<<G) if a==b else 0)
        checks+=1

def ss(a,b,p):
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert (4*a**3+27*b*b)%p
    sq={j*j%p for j in range(1,p)}
    return sum(0 if k==0 else (1 if k in sq else -1)
               for k in ((x**3+a*x+b)%p for x in range(p)))==0

examples = [(-1,1,59),(-1,0,7),(0,1,11)]
assert len({p for a,b,p in examples})==len(examples)
assert all(ss(a,b,p) for a,b,p in examples)
print(f"PASS: {checks} exact character orthogonality sums and {len(examples)} disjoint-prime supersingular checks.")
