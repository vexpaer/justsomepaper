from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit('Usage: python audit_a376586.py b376586.txt')
def add_shift(a,b,shift=0,sign=1):
 c=a.copy()
 for k,v in b.items():c[k+shift]=c.get(k+shift,0)+sign*v
 return {k:v for k,v in c.items() if v}
N=45
# Translate the posted PARI row algorithm literally using one-based i,j.
v=[None]+[{0:1} for _ in range(N+1)]
for i in range(2,N+1):
 for j in range(i+1,N+2):
  d=j-i; shift=(d-1)//2 if d%2 else d
  v[j]=add_shift(v[i],v[j],shift,(-1)**(d+1))
# Independent generating function coefficient recurrence.
T=[{0:1}]
kernel=[]
for i in range(1,N+1):
 m=(i+1)//2
 k=(m-1)*(3*m-2)//2 if i%2 else 3*m*(m-1)//2
 kernel.append((k,(-1)**(m-1)))
 a={}
 for j,(k,s) in enumerate(kernel,1):
  a=add_shift(a,T[i-j],k,s)
 T.append(a)
assert T==v[1:],[(i,T[i],v[i+1]) for i in range(N+1) if T[i]!=v[i+1]][:1]
print('PARI and GF rows exact',N+1)
flat=[]
for a in T:
 flat.extend(a.get(k,0) for k in range(max(a)+1))
data=[tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines() if l and not l.startswith('#')]
assert len(data)>=77 and [i for i,_ in data[:77]]==list(range(77))
for i,a in data:assert flat[i]==a,(i,flat[i],a)
print('published terms',len(data))
p=[0]*(N+1);p[0]=1
for i in range(1,N+1):
 for j in range(i,N+1):p[j]+=p[j-i]
a,b=0,1
for n in range(N+1):
 a,b=b,a+b
 assert T[n].get(0,0)==a and T[n].get(1,0)==0
 assert sum(T[n-k].get(k,0) for k in range(n+1))==p[n]
print('partition, Fibonacci and zero column tests',N+1)
for k in range(16):
 h=k//2+1
 # Numerator by formal multiplication with (1-x-x^2)^h.
 c=[1]
 for i in range(h):
  d=[0]*(len(c)+2)
  for j,v in enumerate(c):
   d[j]+=v;d[j+1]-=v;d[j+2]-=v
  c=d
 maxdeg=k+2*(k//2)
 q=[sum(v*T[n-j].get(k,0) for j,v in enumerate(c) if j<=n) for n in range(N+1)]
 assert all(v==0 for v in q[maxdeg+1:]),(k,maxdeg,q)
 for n in range(k,N-2*h+1):
  assert sum(c[2*h-j]*T[n+j].get(k,0) for j in range(2*h+1))==0
print('column denominators / recurrence exact through k=15, n=45')
