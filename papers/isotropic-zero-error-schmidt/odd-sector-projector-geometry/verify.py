"""Exact rational verification; no numerical solver is required."""
from itertools import product, permutations, combinations
from fractions import Fraction as F
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
CO=[0,479,342,-14,-808]
checks=0

def count(ok):
 global checks
 assert ok
 checks+=1

def matrix(n,j):
 return [[sum(CO[z.bit_count()+j]*(-1)**((z&(x^y)).bit_count()) for z in range(1<<n)) for y in range(1<<n)] for x in range(1<<n)]

def quad(a,M):
 return sum(x*M[i][j]*y for i,x in enumerate(a) for j,y in enumerate(a))

def positive(M):
 # Exact elimination without pivoting: all Schur pivots positive iff PD.
 A=[list(map(F,row)) for row in M]
 for k in range(len(A)):
  v=A[k][k];count(v>0)
  for i in range(k+1,len(A)):
   for j in range(k+1,len(A)):A[i][j]-=A[i][k]*A[k][j]/v

def reps(n,d,restrict):
 maps=[[sum(((x>>i)&1)<<p[i] for i in range(n))^flip for x in range(1<<n)] for p in permutations(range(n)) for flip in range(1<<n)]
 allp=[a for a in product(range(d+1),repeat=1<<n) if sum(a)==5 and restrict(a)]
 return {min(tuple(a[i] for i in m) for m in maps) for a in allp},len(allp)

for n in (3,2):
 data=json.loads((ROOT/f"cq{n}dual.json").read_text())
 expected,total=reps(n,2 if n==3 else 4,lambda a: n==3 or 0 in a)
 count({tuple(q['a']) for q in data}==expected)
 print(f"{n} classical sites: {total} patterns, {len(expected)} orbits")
 H=matrix(n,0);J=matrix(n,1);K=matrix(n,2) if n==2 else None
 bounds=[]
 for q in data:
  a=q['a'];y=q['y'];idx=[i for i,r in enumerate(a) if r==1] if n==3 else [i for i,r in enumerate(a) if 0<r<4]
  base=quad(a,H)
  if n==3:
   count(len(y)==len(idx))
   A=[[int(i==j)*y[i]-1000*J[x][z] for j,z in enumerate(idx)] for i,x in enumerate(idx)]
   positive(A);upper=F(base)+F(sum(y),1000)
   count(upper<21196)
  else:
   r=[a[i] for i in idx];d=len(r);h=[4*x-x*x for x in r];U=[4 if x==2 else 2 for x in r]
   z=q['z'];tp=q['tp'];tm=q['tm'];pairs=list(combinations(range(d),2))
   count(len(y)==len(z)==d and len(tp)==len(tm)==len(pairs) and min(z+tp+tm)>=0)
   T=[[0]*d for _ in range(d)];extra=0
   for (i,j),p,m in zip(pairs,tp,tm):
    T[i][j]=T[j][i]=p-m
    hi=4*min(r[i],r[j])-r[i]*r[j]
    lo=4*max(0,r[i]+r[j]-4)-r[i]*r[j]
    extra+=p*hi-m*lo
   A=[[2*int(i==j)*(y[i]+z[i])+T[i][j]-2000*J[x][v] for j,v in enumerate(idx)] for i,x in enumerate(idx)]
   B=[[2*int(i==j)*y[i]+T[i][j]-2000*K[x][v] for j,v in enumerate(idx)] for i,x in enumerate(idx)]
   positive(A);positive(B)
   upper=base+F(sum(u*v for u,v in zip(y,h))+sum(u*v for u,v in zip(z,U))+extra,1000)
   count(upper<21672)
  bounds.append(upper); print(' ',''.join(map(str,a)),upper)
 print("maximum exact upper",max(bounds))

# Odd n exact sparse construction, with rational Bloch parameter s and
# rational offdiagonal using Pythagorean parametrization.
def pauli_sectors(n,Q):
 # Ignore unit-modulus i phase; trace^2 absolute invariant.
 out=[F(0)]*(n+1)
 for x in sorted({i^j for i,j in Q}):
  entries=[(i,v) for (i,j),v in Q.items() if i^j==x]
  for z in range(1<<n):
   val=sum(v*(-1 if (i&z).bit_count()%2 else 1) for i,v in entries)
   out[(x|z).bit_count()]+=val*val
 return out

def put(Q,a,b,x):
 Q[a,b]=Q.get((a,b),F(0))+x

def pair(Q,i,j,s,t,sign):
 put(Q,i,i,(1+s)/2);put(Q,j,j,(1-s)/2)
 put(Q,i,j,sign*t/2);put(Q,j,i,sign*t/2)

def checkprojector(Q):
 for i,j in product({i for i,j in Q},repeat=2):
  prod=sum(Q.get((i,k),0)*Q.get((k,j),0) for k in {k for k,l in Q})
  count(prod==Q.get((i,j),0))
 count(sum(v for (i,j),v in Q.items() if i==j)==3)

for n in (3,5,7,9,11):
 m=n-2;mask=((1<<m)-1)<<2;D=1<<n
 for u in [F(0),F(1,10),F(1,4),F(1,3),F(1,2),F(3,4),F(1)]:
  s=(1-u*u)/(1+u*u);t=2*u/(1+u*u)
  Q={(0,0):F(1)}
  pair(Q,1,mask|1,s,t,1);pair(Q,2,mask|2,s,t,-1)
  checkprojector(Q);B=pauli_sectors(n,Q)
  count(B[0]==9 and sum(B)==3*D)
  count(B[1]==m*(1+2*s)**2+2)
  count(sum(B[3::2])==D*F(1,2)+D*s*s-B[1])
 for u in [F(0),F(1,2),F(1)]:
  # GHZ +/- span on 0,D-1, one vector supported on 1,D-2.
  # Vary local one-body norms continuously using s on third line.
  s=(1-u*u)/(1+u*u);t=2*u/(1+u*u)
  Q={(0,0):F(1),(D-1,D-1):F(1)}
  pair(Q,1,D-2,s,t,1);checkprojector(Q);B=pauli_sectors(n,Q)
  count(B[1]==n*s*s)
  count(sum(B[3::2])==D*F(1,2)-B[1])
 print("odd n",n,"rank-three sparse projectors: 10 exact checks of full sector formulas")

# Zero-local-Bloch construction exists at every spin-flip parameter s.
# Use distinct complement pairs 0,1,2, with all GHZ coefficients real
# except for the imaginary relative sign in the third vector.
for n in (3,5,7,9,11):
 D=1<<n
 for u in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
  rho=(1-u*u)/(1+u*u);s0=2*u/(1+u*u)
  R={};J={}
  for x in (0,1):pair(R,x,D-1-x,F(0),F(1),1)
  for x,w in [(1,rho*rho),(2,s0*s0)]:
   for i,si in [(x,1),(D-1-x,-1)]:
    for j,sj in [(x,1),(D-1-x,-1)]:put(R,i,j,w*si*sj/2)
  for i,si in [(1,1),(D-2,-1)]:
   for j,sj in [(2,1),(D-3,-1)]:
    put(J,i,j,-rho*s0*si*sj/2);put(J,j,i,rho*s0*si*sj/2)
  idx={i for i,j in R}|{i for i,j in J}
  for i,j in product(idx,repeat=2):
   re=sum(R.get((i,k),0)*R.get((k,j),0)-J.get((i,k),0)*J.get((k,j),0) for k in idx)
   im=sum(R.get((i,k),0)*J.get((k,j),0)+J.get((i,k),0)*R.get((k,j),0) for k in idx)
   count(re==R.get((i,j),0) and im==J.get((i,j),0))
  Br=pauli_sectors(n,R);Bi=pauli_sectors(n,J);B=[x+y for x,y in zip(Br,Bi)]
  count(B[0]==9 and sum(B)==3*D)
  count(B[1]==0)
  count(sum(B[1::2])==D*F(1,2)+D*s0*s0)
 print("odd n",n,"zero-Bloch spin-flip family: 5 full exact checks")

# Target endpoint rational bound and signed support from 3-qubit curve.
l=F(74767439,10**8);u=F(74767440,10**8)
count(l**4<F(5,16)<u**4)
lower=80*(479*4*l**3*(1-u)+342*6*l*l*(1-u)**2-14*4*u*(1-l)**3-808*(1-l)**4)
count(lower>21692)
count(16895+493*11-1150==21168 and 1150<=3*493)
for S in combinations(range(16),5):
 A1=sum(sum(1 if not (x&(1<<i)) else -1 for x in S)**2 for i in range(4))
 count(A1<=36)
count(342*55+137*36==23742)
count(F(496,23742-21196)>F(194,1000))
count(F(20,23742-21672)>F(9,1000))
count(F(496,20592)>F(24,1000))
count(F(496,18400)>F(26,1000))
print("target > 21692, class bounds < 21196 or < 21672. All",checks,"exact assertions PASS.")
