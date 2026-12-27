"""Integer-routed 48x the nonnegative odd-optimal plane variance tester."""
from fractions import Fraction as Q
from collections import Counter
from math import factorial,prod
from types import SimpleNamespace
import sys
from polyblocks_fast import index,P,B,IX,mul,inv,cyc
from verify_fast_odd import weighted_match
C=(1,2,0)

def variance_column(n,y=Q(0)):
 assert n%2
 p,q=y.numerator,y.denominator;t=p+2*q
 c=[t**cyc(g)*p**(3-cyc(g)) for g in P]
 key,hist,tags,orb=index(n,False)
 def contract(func,word):
  u=[func(P[j]) for j in word]
  trace=[c[IX[g]] for g in u];offset=0
  for i,g in enumerate(u):
   z=prod(trace[j] for j in range(len(u)) if j!=i)
   if z:offset+=z*(c[IX[mul(g,B)]]-2*c[IX[mul(g,C)]])
  return offset
 result=[0]*len(tags)
 for word in hist:
  x=12*contract(lambda g:g,word)
  for s in P:
   x+=3*(contract(lambda g:mul(g,s),word)-contract(lambda g:mul(s,mul(g,inv(s))),word))
  if x:
   k=factorial(n)//prod(factorial(s) for s in Counter(word).values())
   result[orb[sum(key[i] for i in word)]]+=k*x
 return result

if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  tags=index(n,False)[2]
  for q in [Q(0),Q(1,4),Q(2,3)]:
   c=variance_column(n,q)
   w=weighted_match(SimpleNamespace(n=n,labels=tags),q)
   assert len(c)==len(w) and not sum(x*y for x,y in zip(c,w))
   print(n,q,sum(x!=0 for x in c),'nonzero coefficients; exact Bell benchmark annihilated',flush=True)
