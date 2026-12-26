from functools import cache
from itertools import combinations,product
from fractions import Fraction

def exact(B,d):
 @cache
 def V(R,g):
  if not R:return -g
  if sum(R)<g:return sum(R)-g
  vals=[]
  for k in range(1,len(R)+1):
   for C in combinations(R,k):
    s=sum(C)
    if (g==0 and k==1) or (g>0 and s>=g and s-max(C)<g):
     vals.append(-V(tuple(x for x in R if x not in C),s-g))
  return max(vals)
 return V(tuple(B),d)
checks=0
for u in (1,2):
 for b in range(u+2,43):
  for c in range(b+2,2*b+11):
   assert exact((u,u+1,b,b+1,c,c+1),1)<=0,(u,b,c)
   checks+=1
print('small-u arrangement representative games:',checks)
# Check sign patterns of all affine comparison functions for an independent
# set of large sample parameters against the representative window.
forms=[(i,j,k) for i,j,k in product(range(-2,3),range(-2,3),range(-8,9)) if i or j or k]
def pattern(b,c):return bytes((i*b+j*c+k>0)-(i*b+j*c+k<0)+1 for i,j,k in forms)
for b0 in (41,42):
 P={pattern(b0,c) for c in range(b0+2,2*b0+11)}
 for b in range(b0+2,151,2):
  # root endpoints, near-roots and tail suffice for every c
  C={b+2,2*b+10}
  for i,j,k in forms:
   if j:
    x=(-i*b-k)//j
    C.update(c for c in range(x-1,x+3) if c>=b+2)
  assert all(pattern(b,c) in P for c in C)
print('large sample sign-pattern replay: PASS')
assert exact(tuple(range(1,11))+(12,),24)==1
assert exact(tuple(range(1,11))+(12,),25)==4
print('Brown-complete jump: 1 -> 4')
