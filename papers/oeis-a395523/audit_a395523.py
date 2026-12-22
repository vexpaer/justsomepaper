from math import lcm
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit('Usage: python audit_a395523.py b395523.txt')
from collections import deque
# Returning to (0,1) modulo M proves periodicity for all integer inputs,
# since the two-term Fibonacci recurrence is invertible backwards.
# The resulting finite self-map captures every input residue modulo M.
def graph(M):
 f=[]
 a,b=0,1%M
 for k in range(M):
  f.append(a)
  a,b=b,(a+b)%M
 assert (a,b)==(0,1%M),(M,a,b)
 indeg=[0]*M
 for v in f: indeg[v]+=1
 q=deque(i for i in range(M) if indeg[i]==0)
 order=[]
 while q:
  i=q.popleft();order.append(i)
  j=f[i];indeg[j]-=1
  if indeg[j]==0:q.append(j)
 visited=set()
 cycles=[]
 for i in range(M):
  if indeg[i] and i not in visited:
   c=[];j=i
   while j not in visited:
    c.append(j);visited.add(j);j=f[j]
   assert j==i
   cycles.append(c)
 depth=[0]*M
 for i in reversed(order):depth[i]=depth[f[i]]+1
 return cycles,max(depth)
def minperiod(a):
 n=len(a); pi=[0]*n
 for i in range(1,n):
  j=pi[i-1]
  while j and a[i]!=a[j]:j=pi[j-1]
  if a[i]==a[j]:j+=1
  pi[i]=j
 p=n-pi[-1]
 return p if n%p==0 else n
data=dict(tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines() if l and not l.startswith('#'))
nchecks=0
for e in range(7):
 M=24*5**e;cycles,depth=graph(M)
 assert depth<=4,(M,depth)
 for d in [1,2,3,4,6,8,12,24]:
  n=d*5**e
  expected=(1 if d in [1,2,4] else 2) if e==0 else 4*5**(e-1)
  # Every residue eventually reaches one of the cycles. The least period
  # of all projected outputs is the lcm of their individual word periods.
  got=lcm(*(minperiod([i%n for i in c]) for c in cycles))
  assert got==expected,(n,got,expected)
  if n in data: assert got==data[n],(n,got,data[n]);nchecks+=1
 print(e,M,'cycles',len(cycles),'depth',depth,'verified divisors',8)
assert nchecks>=42
print('b-file terms matched:',nchecks,'total states across functional graphs:',sum(24*5**e for e in range(7)))
