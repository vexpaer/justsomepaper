#!/usr/bin/env python3
from fractions import Fraction as F
from math import gcd
import json
from pathlib import Path
ORBITS_K12_D30 = [
    ((-5, 1), (2, 1), (-1, 3)),
    ((-7, 1), (5, 3), (-1, 2)),
    ((-4, 1), (7, 3), (-1, 5)),
    ((-9, 1), (3, 2), (-3, 5)),
    ((-11, 1), (7, 5), (-2, 3)),
]
G_K12_D30 = [
    175,
    125, -126, -63, 103,
    -31, 74, 9, 7,
    -21, 42, 2, -11,
    8, 1, -20, -14,
    -21, -8, 10, 1,
]

# Dual B: Principal k=0, p_min(A) >= 7, D = 180 (9 smooth T-orbits)
ORBITS_K0_D180 = [
    ((-5, 1), (2, 1), (-1, 3)),
    ((-7, 1), (5, 3), (-1, 2)),
    ((-4, 1), (7, 3), (-1, 5)),
    ((-13, 3), (11, 5), (-1, 4)),
    ((-9, 1), (3, 2), (-3, 5)),
    ((-11, 1), (7, 5), (-2, 3)),
    ((-7, 2), (13, 5), (-1, 9)),
    ((-17, 1), (5, 4), (-7, 9)),
    ((-19, 1), (11, 9), (-4, 5)),
]
BETA_K0_D180 = [
    -304,
    320, -289,
    -136, 54,
    -105, 25,
    20, 4,
    25, -60,
    -36, 26,
    -37, -3,
    -1, -1,
    -1, 3,
]

# Dual C: Principal k=0, p_min(A) >= 11, D = 1260 (18 smooth T-orbits)
ORBITS_K0_D1260 = [
    ((-5, 1), (2, 1), (-1, 3)),
    ((-7, 1), (5, 3), (-1, 2)),
    ((-4, 1), (7, 3), (-1, 5)),
    ((-13, 3), (11, 5), (-1, 4)),
    ((-9, 1), (3, 2), (-3, 5)),
    ((-11, 1), (7, 5), (-2, 3)),
    ((-5, 2), (11, 3), (1, 7)),
    ((-19, 5), (17, 7), (-1, 6)),
    ((-17, 3), (13, 7), (-2, 5)),
    ((-6, 1), (9, 5), (-3, 7)),
    ((-13, 1), (4, 3), (-5, 7)),
    ((-15, 1), (9, 7), (-3, 4)),
    ((-7, 2), (13, 5), (-1, 9)),
    ((-23, 5), (19, 9), (-2, 7)),
    ((-8, 1), (11, 7), (-5, 9)),
    ((-17, 1), (5, 4), (-7, 9)),
    ((-19, 1), (11, 9), (-4, 5)),
    ((-11, 4), (23, 7), (1, 15)),
]
BETA_K0_D1260 = [
    -333,
    353, -315,
    -167, 78,
    -130, 39,
    24, -9,
    17, -42,
    -48, 120,
    -36, -13,
    -6, 11,
    -5, 25,
    2, -8,
    102, -19,
    4, 24,
    -4, -6,
    -5, 11,
    13, 16,
    10, -8,
    -4, -1,
    9, -14,
]


def build(orbs,b,D,k,name):
 d={}
 def add(m,ar=0,ai=0,br=0,bi=0):
  if m<0:m=-m;br=-br;bi=-bi
  if m==0:br=bi=0
  a=d.setdefault(m,[0,0,0,0]);a[0]+=ar;a[1]+=ai;a[2]+=br;a[3]+=bi
 def m(t):assert D%t[1]==0;return D*t[0]//t[1]
 if k==0:
  add(D,1000);add(0,b[0]);add(3*D,-b[0])
  for j,(u,v,w) in enumerate(orbs):
   a,c=b[1+2*j:3+2*j];add(m(u),a+c);add(m(v),-a);add(m(w),-c)
 else:
  add(D,-1000,0,0,1000);add(0,2*b[0]);add(3*D,4*b[0])
  for j,(u,v,w) in enumerate(orbs):
   a,c,e,f=b[1+4*j:5+4*j]
   for t,t1,g,h,sgn in [(u,v,a,c,-1),(u,w,e,f,1)]:
    add(m(t),2*g,0,2*h,0);add(m(t1),g,-sgn*h,h,sgn*g)
 return {'name':name,'den':1000 if k==0 else 2000,'terms':[[m,*a]for m,a in sorted(d.items())if any(a)]}
def smooth(a,allowed):
 a=abs(a)
 assert a>0
 for p in allowed:
  while a%p==0:a//=p
 return a==1
P=json.loads(Path(__file__).with_name('coefficients.json').read_text())
for j,(orbs,b,D,k,name,allowed) in enumerate([(ORBITS_K12_D30,G_K12_D30,30,1,'np30',(2,3,5)),(ORBITS_K0_D180,BETA_K0_D180,180,0,'p180',(2,3,5)),(ORBITS_K0_D1260,BETA_K0_D1260,1260,0,'p1260',(2,3,5,7))]):
 assert build(orbs,b,D,k,name)==P[j]
 for u,v,w in orbs:
  for a,c in [(u,v),(v,w),(w,u)]:
   t=F(*a);assert (t-3)/(t+1)==F(*c)
   assert D%t.denominator==0 and smooth(t.denominator,allowed) and smooth((t+1).numerator,allowed) and smooth((t+1).denominator,allowed)
 print(name,len(orbs),'ordered cycles + exact coefficients PASS')
