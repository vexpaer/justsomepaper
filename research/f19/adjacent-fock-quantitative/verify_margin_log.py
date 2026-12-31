#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction
r={}
for f in ['verification.log','m2-optimized.log']:
 for line in Path(f).read_text().splitlines():
  t=line.split()
  if len(t)!=9 or t[2:6]!=['cells','min','4x','gap']:
   raise ArithmeticError((f,line))
  m,c=int(t[0]),int(t[1]);q=Fraction(int(t[6]),int(t[8]))
  if m in r or c!=512*40*256 or q<=Fraction(4,250):raise ArithmeticError((m,c,q))
  r[m]=q
if set(r)!=set(range(2,9)):raise ArithmeticError(r)
print('Seven complete replay summaries, exact minimum fourfold margin:',min(r.values()),'> 4/250.')
