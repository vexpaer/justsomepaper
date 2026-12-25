#!/usr/bin/env python3
"""Exact local-window orbit statistics and independent full torus replay for A386970."""
from collections import Counter
# Original window patterns from the pinned source. Columns are row 0,1,2 bits.
PHASES=[
 (["000"]*6,4,0,0,31,0,["000","110","101","000","001","110"],0,0,3),
 (["000","000","000","000","110","101"],3,0,3,30,3,["000","110","101","000","000","000"],0,0,3),
 (["000","001","110","000","000","110","101"],4,0,3,55,0,["011","111","000","011","101","010","000"],5,2,2),
 (["101","010","000"],1,2,2,6,7,["000","101","010"],2,2,2),
 (["101","010","000","011","111"],1,2,2,18,2,["000","000","101","000","110"],4,1,2)
]
def window(spec):
 cols,x,y,d,k,outside,end,X,Y,D=spec
 g=[[int(q)for q in row]for row in cols];h=Counter();v=Counter()
 for _ in range(k):
  v[x,y]+=1;d=(d+(-1 if g[x][y] else 1))%4;g[x][y]^=1
  x+=(d==1)-(d==3);y=(y+(d==2)-(d==0))%3
  assert 0<=x<len(g)
  h[sum(map(sum,g))+outside]+=1
 assert g==[[int(q)for q in row]for row in end] and (x,y,d)==(X,Y,D)
 return h,v
H,V=zip(*(window(spec)for spec in PHASES))
SLOPE=(0,0,0,0,0,0,12,18,12,24,24,6)
CONST=(1,2,2,4,4,6,7,6,8,-4,-14,-6)
def closed_hist(n):return {k:n*a+b for k,(a,b)in enumerate(zip(SLOPE,CONST))}
def closed_vis(n):
 return [(14,14,12),(12,10,10),(10,6,8),(10,10,8)]+[(12,10,10),(10,10,12),(10,12,10)]*(n-2)+[(10,10,8),(6,10,8),(10,12,10)]
def from_windows(n):
 assert n>=2
 h=Counter({0:1,6:-1})
 for k,mul in enumerate([1,n-2,1,3*n-6,1]):
  for j,v in H[k].items():h[j]+=2*mul*v
 m=3*n+1;half=Counter()
 def add(v,b):
  for (x,y),k in V[v].items():half[(b+x)%m,y]+=k
 add(0,m-4)
 for k in range(n-2):add(1,m-7-3*k)
 add(2,m-1)
 for k in range(3*n-6):add(3,3+k)
 add(4,m-4)
 visit=[tuple(half[x,y]+half[(-x)%m,(1-y)%3]for y in range(3))for x in range(m)]
 return dict(sorted(h.items())),visit

def independently(n,mirror=False,black=False):
 # Independent full-torus byte array and toroidal movement, not phase transitions.
 m=3*n+1;grid=bytearray(3*m);vis=[0]*(3*m);x=y=d=changed=0;h=Counter();T=96*n+16
 for t in range(T):
  h[changed]+=1
  if t:assert changed>0
  i=3*x+y;vis[i]+=1;current=grid[i]^black
  d=(d+(-1 if current^mirror else 1))%4
  changed+=1-2*grid[i];grid[i]^=1
  x=(x+(d==1)-(d==3))%m;y=(y+(d==2)-(d==0))%3
 assert changed==0 and (x,y,d)==(0,0,0)
 actual=[tuple(vis[3*x:3*x+3])for x in range(m)]
 # Horizontal reflection interchanges turn rules; uniform black swaps them.
 if mirror^black:actual=[actual[(-x)%m]for x in range(m)]
 return dict(sorted(h.items())),actual
if __name__=='__main__':
 for j,h in enumerate(H,1):print('phase',j,dict(sorted(h.items())))
 print('population law',list(zip(SLOPE,CONST)))
 assert sum(SLOPE)==96 and sum(CONST)==16
 assert sum(i*v for i,v in enumerate(SLOPE))==816 and sum(i*v for i,v in enumerate(CONST))==-30
 steps=0
 for n in range(2,501):
  h=closed_hist(n);v=closed_vis(n)
  assert from_windows(n)==(h,v)
  assert len(v)==3*n+1 and sum(map(sum,v))==sum(h.values())==96*n+16
  assert Counter(c for row in v for c in row)=={6:2,8:4,10:6*n-2,12:3*n-3,14:2}
  for mirror,black in [(False,False),(True,False),(False,True),(True,True)]:
   assert independently(n,mirror,black)==(h,v),(n,mirror,black)
   steps+=96*n+16
 print('1996 full trajectories;',steps,'steps; all occupation and flip counts PASS')
