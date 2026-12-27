import json,glob
from fractions import Fraction as F
known={}
for p in glob.glob('aff17v2_*.jsonl'):
 for l in open(p):
  k,z=json.loads(l);known[k]=z
def box(p):
 b=[F(1,3),F(1),F(0),F(1,2)]
 for t in p:
  a=0 if b[1]-b[0]>=b[3]-b[2] else 2;m=(b[a]+b[a+1])/2;b[a+(t=='0')]=m
 return list(map(float,b))
def pending(p):
 if p in known:return []
 if any(k.startswith(p)for k in known):return pending(p+'0')+pending(p+'1')
 # stagger broad uncovered boxes in the hardest area.
 x,X,y,Y=box(p)
 if len(p)<9 and x<.58 and X>.47 and y<.5 and Y>.42:
  return pending(p+'0')+pending(p+'1')
 return [p]
p=pending('');print(' '.join(p))
