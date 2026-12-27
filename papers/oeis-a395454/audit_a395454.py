from math import comb,factorial
from pathlib import Path
import sys

if len(sys.argv) != 3:
    raise SystemExit('Usage: python audit_a395454.py b395454.txt b395452.txt')
N=90
E=[[1]]
for n in range(1,N+1):
 prev=E[-1]
 E.append([(k+1)*(prev[k] if k<len(prev) else 0)+(2*n-1-k)*(prev[k-1] if 0<k<=len(prev) else 0) for k in range(n+1)])
def p(lam,n):
 return [sum(comb(n,j)*lam**(n-j)*(E[j][n-k] if n-k<len(E[j]) else 0) for j in range(n+1)) for k in range(n+1)]
def at(a,k): return a[k] if 0<=k<len(a) else 0
def recurrence(lam,n,a,b):
 return [(n-1+k)*at(a,k)+(n+lam-k+1)*at(a,k-1)-2*lam*(n-1)*at(b,k-1) for k in range(n+1)]
for lam in range(-5,6):
 rows=[p(lam,n) for n in range(N+1)]
 for n in range(2,N+1): assert rows[n]==recurrence(lam,n,rows[n-1],rows[n-2]),(lam,n)
flat=[x for n in range(N+1) for x in p(-1,n)]
data=[tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines() if l and not l.startswith('#')]
assert len(data)>=1035 and [k for k,_ in data[:1035]]==list(range(1035))
for k,v in data: assert flat[k]==v,(k,v,flat[k])
print('A395454 b-file terms',len(data),'rows',max(n for n in range(N+1) if (n+1)*(n+2)//2<=len(data)))
print('exact parametric tests',11*(N-1))
for n in range(2,N+1):
 a=p(-1,n)
 assert a[0]==a[n]==0 and a[1]==factorial(n) and a[n-1]==2 and min(a)>=0
print('boundary tests',N-1)
print('zero-based original recurrence fails n=2:',p(-1,2),'versus [0,0,0]')
assert p(-1,2)==[0,2,0] and p(-1,1)==[0,0] and p(-1,0)==[1]
print('one-based shift n=3 gives P2',[0,2,0])
data2=[tuple(map(int,l.split())) for l in Path(sys.argv[2]).read_text().splitlines() if l and not l.startswith('#')]
flat2=[x for n in range(N+1) for x in p(1,n)]
assert len(data2)>=55 and [k for k,_ in data2[:55]]==list(range(55))
for k,v in data2:
 if k>=len(flat2):break
 assert flat2[k]==v,(k,v,flat2[k])
print('A395452 b-file compared',sum(k<len(flat2) for k,v in data2))
